use super::*;

#[derive(Default, Serialize, Deserialize)]
pub(super) struct Dictionary {
    pub(super) prefixes: Vec<Name>,
    pub(super) retired: usize,
}

#[derive(Default)]
pub(super) struct ListIds {
    pub(super) dictionary: Whole<Dictionary>,
    pub(super) ranges: lines::Array<[u32; 2]>,
    pub(super) bytes: lines::Array<u8>,
}

impl ListIds {
    pub(super) fn choose(open: &Map<OpenRow>, count: usize) -> (Self, bool) {
        let mut ids = Self::default();
        const MIN: usize = 16;
        let prefix = open.common_prefix();
        if prefix.len() >= MIN {
            ids.dictionary.prefixes.push(prefix.into());
            return (ids, false);
        }
        let keys = open.sample_keys(1024);
        for group in keys.chunk_by(|a, b| a.as_bytes().get(..MIN) == b.as_bytes().get(..MIN)) {
            if group.len() < 4 || group[0].len() < MIN {
                continue;
            }
            let first = group[0];
            let len = first.bytes().zip(group.last().unwrap().bytes()).take_while(|(a, b)| a == b).count();
            let len = first.floor_char_boundary(len);
            if len >= MIN {
                ids.dictionary.prefixes.push(first[..len].into());
            }
        }
        let ranks = ids.dictionary.prefixes.is_empty()
            && (1024..1 << 23).contains(&count)
            && count <= u32::MAX as usize / events::LONG_NAME
            && keys.iter().map(|key| key.len()).sum::<usize>() >= 24 * keys.len();
        if ranks {
            ids.ranges = Vec::with_capacity(count).into();
        } else if ids.dictionary.prefixes.is_empty() && count >= 16384 {
            for width in (4..=MIN.max(prefix.len() + 3)).rev() {
                let mut hits = 0;
                for group in keys.chunk_by(|a, b| a.get(..width) == b.get(..width)) {
                    if group.len() >= 2
                        && let Some(part) = group[0].get(..width)
                    {
                        ids.dictionary.prefixes.push(part.into());
                        hits += group.len();
                    }
                }
                if hits * 16 >= keys.len() * 15 {
                    return (ids, false);
                }
                ids.dictionary.prefixes.clear();
            }
            if prefix.len() >= 4 {
                ids.dictionary.prefixes.push(prefix.into());
            }
        }
        (ids, ranks)
    }

    pub(super) fn plain(&self) -> bool {
        self.ranges.is_empty() && self.dictionary.prefixes.is_empty()
    }

    pub(super) fn code(rank: usize) -> Name {
        let digits = [18, 12, 6, 0].map(|shift| b'!' + ((rank >> shift) & 63) as u8);
        std::str::from_utf8(&digits).unwrap().into()
    }

    pub(super) fn append(&mut self, id: &str) -> Name {
        let start = self.bytes.len() as u32;
        self.bytes.extend(id.as_bytes());
        self.ranges.push([start, self.bytes.len() as u32]);
        Self::code(2 * self.ranges.len() - 1)
    }

    pub(super) fn key(&self, [start, end]: [u32; 2]) -> &[u8] {
        self.bytes.slice(start as usize..end as usize)
    }

    pub(super) fn encode(&self, id: &str) -> Option<Name> {
        if !self.ranges.is_empty() {
            let i = self.ranges.partition_point(|r| self.key(*r) < id.as_bytes());
            return Some(if i < self.ranges.len() && self.key(self.ranges[i]) == id.as_bytes() {
                Self::code(2 * i + 1)
            } else {
                name!("{}{id}", Self::code(2 * i))
            });
        }
        if self.dictionary.prefixes.is_empty() {
            return None;
        }
        let n = self.dictionary.prefixes.partition_point(|p| p.as_str() <= id);
        Some(self.encode_prefix(id, n))
    }

    pub(super) fn encode_prefix(&self, id: &str, n: usize) -> Name {
        let gap = '!' as u32 + 2 * n as u32;
        let (tag, rest) = if n > 0
            && let Some(rest) = id.strip_prefix(self.dictionary.prefixes[n - 1].as_str())
        {
            (gap - 1, rest)
        } else {
            (gap, id)
        };
        let mut encoded = Name::default();
        encoded.push(char::from_u32(tag).unwrap());
        encoded.push_str(rest);
        encoded
    }

    pub(super) fn pieces<'a>(&'a self, id: &'a str) -> (&'a str, &'a str) {
        if !self.ranges.is_empty() {
            let rank = id.as_bytes()[..4].iter().fold(0usize, |n, &b| n * 64 + (b - b'!') as usize);
            return (
                "",
                if rank % 2 == 0 { &id[4..] } else { std::str::from_utf8(self.key(self.ranges[rank / 2])).unwrap() },
            );
        }
        if self.dictionary.prefixes.is_empty() {
            return ("", id);
        }
        let mut chars = id.chars();
        let tag = chars.next().unwrap() as usize - '!' as usize;
        let rest = chars.as_str();
        (if tag % 2 == 1 { &self.dictionary.prefixes[tag / 2] } else { "" }, rest)
    }

    pub(super) fn expand_into<'a>(&'a self, raw: &'a str, buffer: &'a mut String) -> &'a str {
        let (prefix, rest) = self.pieces(raw);
        if prefix.is_empty() {
            return rest;
        }
        buffer.clear();
        buffer.reserve(prefix.len() + rest.len());
        buffer.push_str(prefix);
        buffer.push_str(rest);
        buffer
    }

    pub(super) fn decode<'a>(&'a self, id: &'a str) -> std::borrow::Cow<'a, str> {
        let (prefix, rest) = self.pieces(id);
        if prefix.is_empty() { rest.into() } else { format!("{prefix}{rest}").into() }
    }

    pub(super) fn seek(&self, key: &mut String) {
        if self.plain() {
            return;
        }
        let fields = match key.split(' ').next().unwrap() {
            "m" | "f" | "v" | "in" => 3,
            _ => 2,
        };
        if let Some((i, _)) = key.match_indices(' ').nth(fields - 1) {
            let id = self.encode(&key[i + 1..]).unwrap();
            key.truncate(i + 1);
            key.push_str(&id);
        }
    }
}
