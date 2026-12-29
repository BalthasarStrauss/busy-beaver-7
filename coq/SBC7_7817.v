(* SBC7_7817.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7817) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7817_00 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD1LE_1LE1RB_0LB0RF_---0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7817_01 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD1LE_1LE1RF_0LB0RG_0RE1RC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7817_02 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD1LF_1LE1RB_0RC0RG_0LB0RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7817_03 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD1RE_1LE1RF_0LB0LF_1RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7817_04 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD1RE_1LE1RF_0LB0LG_1RA---_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7817_05 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD1RE_1LE1RF_0LB0RG_0RE0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7817_06 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD1RE_1LE1RF_0LB0RG_1RA---_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7817_07 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD1RE_1LE1RF_0LB1LA_1RA0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7817_08 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD1RE_1LE1RF_0LB1LF_1RA0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7817_09 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD1RE_1LE1RF_0LB1LG_1RA---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7817_10 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD1RE_1LE1RF_0LB1LG_1RA---_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7817_11 : ~halts (TM_from_str "1RB1LC_1RC0LC_1LD0RA_0LG0RE_---0RF_1LD1LA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RC_1RD0LA_0RG0LE_---0LF_1RD1RA_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7817_12 : ~halts (TM_from_str "1RB1LC_1RC0LC_1LD0RA_0LG0RE_---0RF_1LD1RB_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RC_1RD0LA_0RG0LE_---0LF_1RD1LB_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7817_13 : ~halts (TM_from_str "1RB1LC_1RC0LC_1LD0RF_1LE0LD_0LA0LG_1RB0RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RC_1RD0LF_1RE0RD_0RA0RG_1LB0LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_7817_14 : ~halts (TM_from_str "1RB1LC_1RC0LC_1LD1LF_1LF0RE_0LA0RD_0LG1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RC_1RD1RF_1RF0LE_0RA0LD_0RG1LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
