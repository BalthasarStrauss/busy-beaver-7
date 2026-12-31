(* SBC7_9935.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9935) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_9935_00 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD0LG_0LE0RA_1LA1RE_0RB1RC_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_9935_01 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD0LG_0LE0RA_1LA1RE_0RF1RC_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9935_02 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD0RB_1RE0LA_0LD---_1LC1LG_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9935_03 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD0RB_1RE0LA_0LD---_1LC1RG_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_9935_04 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD0RB_1RE0LA_0LD---_1LG1LA_0LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_9935_05 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD0RB_1RE0LA_0LD---_1LG1LA_1RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_9935_06 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD0RB_1RE0LA_0LD---_1LG1LA_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_9935_07 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD0RB_1RE0LA_0LD1RG_1LD1LA_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_9935_08 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD0RB_1RE0LA_1LD---_0LG1LA_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_9935_09 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD0RB_1RE0LA_1LD---_1LG1LA_0LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_9935_10 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD0RB_1RE0LA_1LD---_1LG1LA_1RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_9935_11 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD0RB_1RE0LA_1LD---_1LG1LA_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_9935_12 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD0RB_1RE0LA_1LD0RG_1LD1LA_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_9935_13 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD0RB_1RE0LA_1LD1RG_1LD1LA_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_9935_14 : ~halts (TM_from_str "1RB1LF_0RC1RD_0LD0RB_1RE0LA_0LA0LC_1LG0RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.
