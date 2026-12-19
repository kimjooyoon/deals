//! `deals`: settles a document in the Deals Language, and answers questions about it.

mod ask;
mod ledger;
#[rustfmt::skip]
mod rules;
#[cfg(test)]
mod tests;

fn main() -> std::process::ExitCode {
    ask::TOOL.main()
}
