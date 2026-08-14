//! Sort-merge counterparts of all 70 JOB-light queries.
//! Each query uses the same const parameters and result type as nested_loop.
//! No primary-key or presorted-input assumptions are required.

mod merge;

pub mod q1;
pub mod q12_14;
pub mod q15_and_17_18;
pub mod q16_and_19;
pub mod q2;
pub mod q20_22;
pub mod q23_25;
pub mod q26_27;
pub mod q28_29;
pub mod q30;
pub mod q31;
pub mod q32;
pub mod q33;
pub mod q34_and_36;
pub mod q35;
pub mod q37;
pub mod q38;
pub mod q39;
pub mod q3_4;
pub mod q40;
pub mod q41_and_43;
pub mod q42;
pub mod q44;
pub mod q45_and_47;
pub mod q46;
pub mod q48;
pub mod q49;
pub mod q5;
pub mod q50;
pub mod q51_52;
pub mod q53_55;
pub mod q56_57_and_66_67;
pub mod q58_and_60;
pub mod q59;
pub mod q61;
pub mod q62_and_70;
pub mod q63_64;
pub mod q65;
pub mod q68_69;
pub mod q6_8;
pub mod q9_11;
