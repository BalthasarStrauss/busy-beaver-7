(* Extra_CTL7_00.v — 7 machine-checked BB(7) MITM-CTL proofs (shard 0) *)
From BusyCoq Require Import CTL7_Base.

(* ng4x4 *)
Lemma ctl_000_00 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RE_1LE1LG_0LA0LF_0RD0LC_---1RD") c0.
Proof. Nsolve_cert (MITMDFA 100000 100000 [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15] [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15] sym_id n_sym). Qed.

(* trace_32x32 *)
Lemma ctl_000_01 : ~halts (TM_from_str "1RB0LD_1RC0RE_1RD1LG_1LE1RF_1LC0LF_1LA0RA_---1RC") c0.
Proof. Nsolve_cert (MITMDFA 100000 100000 [0;1;5;6;9;14;10;15;4;2;4;3;21;16;10;15;10;15;4;7;4;8;10;15;10;15;10;15;21;17;21;19;23;16;25;16;27;15;26;16;28;15;4;18;29;15;4;20;30;15;4;22;4;24;4;11;4;12;4;13;4;13;30;15] [0;1;3;6;2;4;2;5;9;17;10;18;21;13;11;19;12;20;2;7;2;8;2;24;2;25;21;13;22;30;23;31;23;31;21;26;21;27;21;28;21;29;2;5;2;25;2;25;12;20;12;20;21;13;21;13;21;13;21;13;21;29;21;29] sym_id n_sym). Qed.

(* ng3x3 *)
Lemma ctl_000_02 : ~halts (TM_from_str "1RB0RA_0LC0RC_0LD1LC_1RE0LA_1RF---_0RG1RA_0LF1RE") c0.
Proof. Nsolve_cert (MITMDFA 100000 100000 [0;1;2;3;4;5;6;7;0;1;2;3;4;5;6;7] [0;1;2;3;4;5;6;7;0;1;2;3;4;5;6;7] sym_id n_sym). Qed.

(* ng4x4 *)
Lemma ctl_000_03 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD0LC_0RA0LB_0RF---_1RD1RG_0LA1LF") c0.
Proof. Nsolve_cert (MITMDFA 100000 100000 [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15] [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15] sym_id n_sym). Qed.

(* ng2x2 *)
Lemma ctl_000_04 : ~halts (TM_from_str "1RB1LE_1RC0RE_0LD0RG_0RF1LE_0RA0LF_0LE1LF_1RD---") c0.
Proof. Nsolve_cert (MITMDFA 100000 100000 [0;1;2;3;0;1;2;3] [0;1;2;3;0;1;2;3] sym_id n_sym). Qed.

(* ng2x2 *)
Lemma ctl_000_05 : ~halts (TM_from_str "1RB1RC_1RC0RE_0LD0RG_0RF1LE_0RA0LF_0LE1LF_1RD---") c0.
Proof. Nsolve_cert (MITMDFA 100000 100000 [0;1;2;3;0;1;2;3] [0;1;2;3;0;1;2;3] sym_id n_sym). Qed.

(* ng3x3 *)
Lemma ctl_000_06 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LD0LC_0RA0LB_0LF---_1RD1LA_0RF1LB") c0.
Proof. Nsolve_cert (MITMDFA 100000 100000 [0;1;2;3;4;5;6;7;0;1;2;3;4;5;6;7] [0;1;2;3;4;5;6;7;0;1;2;3;4;5;6;7] sym_id n_sym). Qed.
