(* SBC7_4599.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4599) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4599_00 : ~halts (TM_from_str "1RB0RA_0RC0LA_0RD1RB_1LE1RB_0LF---_0LG0LE_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_0LD1LB_1RE1LB_0RF---_0RG0RE_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4599_01 : ~halts (TM_from_str "1RB0RA_0RC0LA_0RD1RB_1LE1RB_0LF---_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_0LD1LB_1RE1LB_0RF---_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_4599_02 : ~halts (TM_from_str "1RB0RA_0RC0LA_0RD1RG_1LE1LA_0LF---_0LG0LE_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_0LD1LG_1RE1RA_0RF---_0RG0RE_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4599_03 : ~halts (TM_from_str "1RB0RA_0RC0LA_0RD1RG_1LE1RB_0LF---_0LG0LE_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_0LD1LG_1RE1LB_0RF---_0RG0RE_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_4599_04 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LB0RD_1LE1LA_0LF---_0LG0LE_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RB0LD_1RE1RA_0RF---_0RG0RE_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_4599_05 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LB0RD_1LE1LA_0LF---_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RB0LD_1RE1RA_0RF---_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_4599_06 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LB0RD_1LE1LG_0LF---_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RB0LD_1RE1RG_0RF---_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4599_07 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LB0RD_1LE1RB_0LF---_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RB0LD_1RE1LB_0RF---_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4599_08 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD0LF_0LE0RF_1RB1LC_0RA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD0RF_0RE0LF_1LB1RC_0LA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4599_09 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD0LF_0LE0RF_1RB1LC_0RE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD0RF_0RE0LF_1LB1RC_0LE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4599_10 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD0LF_0LE0RG_1RB1LC_0RA---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD0RF_0RE0LG_1LB1RC_0LA---_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4599_11 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD0LF_0LE1RC_1RB1LC_0RA0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD0RF_0RE1LC_1LB1RC_0LA0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4599_12 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD0LF_0LE1RC_1RB1LC_0RE0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD0RF_0RE1LC_1LB1RC_0LE0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4599_13 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD0LF_0LE1RF_1RB1LC_0RA0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD0RF_0RE1LF_1LB1RC_0LA0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4599_14 : ~halts (TM_from_str "1RB0RA_0RC0LA_1LD0LF_0LE1RF_1RB1LC_0RE0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_1RD0RF_0RE1LF_1LB1RC_0LE0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
