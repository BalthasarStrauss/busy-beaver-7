(* SBC7_10276.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10276) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10276_00 : ~halts (TM_from_str "1RB1LG_0RC0RC_0LD1RA_1LE0RE_1LG0RF_---0RB_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10276_01 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD---_0LD1LE_1LF0LD_1RA1RF_0RF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10276_02 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD0LC_1LE1RB_0LF0LE_0LA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_0LD0RC_1RE1LB_0RF0RE_0RA0LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10276_03 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD0LC_1LE1RB_0LF0LE_1LA0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_0LD0RC_1RE1LB_0RF0RE_1RA0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10276_04 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD0LC_1LE1RB_0LF0LE_1LA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_0LD0RC_1RE1LB_0RF0RE_1RA0LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10276_05 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD0LD_1LE1RA_1RF1LF_---1RD_0LC0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10276_06 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD0LE_1LE1RB_0LF0LE_1LA0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_0LD0RE_1RE1LB_0RF0RE_1RA0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10276_07 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD0LE_1LE1RB_0LF1LB_1LA0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_0LD0RE_1RE1LB_0RF1RB_1RA0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10276_08 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD0RG_1LE1RB_0LF0LE_0LA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_0LD0LG_1RE1LB_0RF0RE_0RA0LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10276_09 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD1LE_1LE1RB_0LF0LE_0LA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_0LD1RE_1RE1LB_0RF0RE_0RA0LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10276_10 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD1LE_1LE1RB_0LF0LE_1LA0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_0LD1RE_1RE1LB_0RF0RE_1RA0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10276_11 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD1LE_1LE1RB_0LF0LE_1LA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_0LD1RE_1RE1LB_0RF0RE_1RA0LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_10276_12 : ~halts (TM_from_str "1RB1LG_0RC0RC_1LD0LF_0RD1RE_0RF1RA_1LC0RA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_10276_13 : ~halts (TM_from_str "1RB1LG_0RC0RC_1LD1RA_0LE0LE_1RF0LF_1LE1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_1RD1LA_0RE0RE_1LF0RF_1RE1RC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_10276_14 : ~halts (TM_from_str "1RB1LG_0RC0RC_1LD1RA_0LE0LE_1RF0LF_1LE1LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_1RD1LA_0RE0RE_1LF0RF_1RE1RC_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.
