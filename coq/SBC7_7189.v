(* SBC7_7189.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7189) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7189_00 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0LA_0RE0RB_1LA---_0LC0RG_1LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7189_01 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0LA_1LE0RE_1RC---_0LC0RG_1LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7189_02 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0LA_1RE0RB_1RF---_0LC0RG_1LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7189_03 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0LC_1LE---_1LE0LF_0RB1RG_0LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7189_04 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0LC_1LE---_1LE0LF_0RB1RG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7189_05 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0LC_1LE---_1LE0LF_1LF1RG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7189_06 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0RB_0RE0LG_0LF---_1RG1RC_1LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110011 d1a=11 *)
Lemma sbc7_7189_07 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0RB_1LE0RG_0LA---_0RD0LF_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;0;1;1] [1;1;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110011 d1a=11 *)
Lemma sbc7_7189_08 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0RB_1LE0RG_0LA---_0RD0LF_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;0;1;1] [1;1;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110011 d1a=11 *)
Lemma sbc7_7189_09 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0RB_1LE0RG_0LA---_0RD0LF_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;0;1;1] [1;1;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7189_10 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0RB_1RE0LG_0RF---_1RG1RC_1LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7189_11 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0RC_0LE---_1LE0LA_1RG0RB_0LD0RG") c0.
Proof. solve_sbc7_vm 5000%N 1%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7189_12 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0RD_1LE---_0LE1LA_0RG0RB_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 1%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7189_13 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0RD_1LE---_0LE1LA_0RG0RB_0RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 1%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7189_14 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LC0LD_---1LE_1RA0LD_1RG0RG_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
