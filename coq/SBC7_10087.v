(* SBC7_10087.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10087) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_10087_00 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD1RB_0LA0RE_---1LA_1LA0LG_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LC_1RD1LB_0RA0LE_---1RA_1RA0RG_1LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10087_01 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD---_1RE1LE_0RF0RB_1RG1RG_1LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_10087_02 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD0RB_1RE0LA_0LD---_1LA1LG_1RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_10087_03 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD0RB_1RE0LA_0LD---_1LA1LG_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_10087_04 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD0RB_1RE0LA_0LD1RG_1LA1LD_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_10087_05 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD0RB_1RE0LA_1LD---_1LA0LG_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_10087_06 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD0RB_1RE0LA_1LD---_1LA1LG_1RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_10087_07 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD0RB_1RE0LA_1LD---_1LA1LG_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_10087_08 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD0RB_1RE0LA_1LD0RG_1LA1LD_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10087_09 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD1RB_1RE0LA_0LD---_1LG0LA_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10087_10 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD1RB_1RE0LA_0LD---_1RG0LA_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10087_11 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD1RB_1RE0LA_0LF---_1LG0LA_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10087_12 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD1RB_1RE0LA_0LF---_1RG0LA_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10087_13 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD1RB_1RE1RE_0LF---_1LG0LA_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10087_14 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD1RB_1RE1RE_0LF---_1RG0LA_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
