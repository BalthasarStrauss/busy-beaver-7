(* SBC7_10926.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10926) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10926_00 : ~halts (TM_from_str "1RB1RC_0LC1LD_0RD1LB_1LE0RA_1RD1RF_---0RG_1LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10926_01 : ~halts (TM_from_str "1RB1RC_0LC1LD_0RF0LD_0LE1RG_1RC1LB_1LD0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1RD_0LF0RD_0RE1LG_1LC1RB_1RD0LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10926_02 : ~halts (TM_from_str "1RB1RC_0LC1LD_0RG0LD_0LE0RE_1RF1LB_0LA---_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1RD_0LG0RD_0RE0LE_1LF1RB_0RA---_1RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10926_03 : ~halts (TM_from_str "1RB1RC_0LC1LD_0RG0LD_0LE1RF_1RF1LB_0LA---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1RD_0LG0RD_0RE1LF_1LF1RB_0RA---_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10926_04 : ~halts (TM_from_str "1RB1RC_0LC1LD_1RE1LD_0LB0LG_0RF---_0RA0RE_0RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10926_05 : ~halts (TM_from_str "1RB1RC_0LC1LD_1RE1LD_0LB0LG_0RF0LB_0RA0RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10926_06 : ~halts (TM_from_str "1RB1RC_0LC1LD_1RE1LD_0LB0LG_0RF0LC_0RA0RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10926_07 : ~halts (TM_from_str "1RB1RC_0LC1LD_1RE1LD_0LB0LG_0RF0LE_0RA0RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10926_08 : ~halts (TM_from_str "1RB1RC_0LC1LD_1RE1LD_0LB0LG_0RF0LE_0RA0RE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10926_09 : ~halts (TM_from_str "1RB1RC_0LC1LD_1RE1LD_0LB0LG_0RF0RD_0RA0RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10926_10 : ~halts (TM_from_str "1RB1RC_0LC1LD_1RE1LD_0LB0RE_0RF0LG_0RA0RE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10926_11 : ~halts (TM_from_str "1RB1RC_0LC1LD_1RE1LD_0LB0RE_0RF0LG_0RA0RE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10926_12 : ~halts (TM_from_str "1RB1RC_0LC1LD_1RE1LD_0LB0RE_0RF0LG_0RA0RE_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10926_13 : ~halts (TM_from_str "1RB1RC_0LC1LD_1RE1LD_0LB0RE_0RF0LG_0RA0RE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10926_14 : ~halts (TM_from_str "1RB1RC_0LC1LD_1RE1LD_0LB0RG_0RF---_0RA0RE_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
