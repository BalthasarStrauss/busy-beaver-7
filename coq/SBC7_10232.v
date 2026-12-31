(* SBC7_10232.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10232) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_10232_00 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1RB_0LE0RD_0RE1LF_0LA---_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1LB_0RE0LD_0LE1RF_0RA---_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_10232_01 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1RB_0LE0RD_0RE1LF_0LA---_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1LB_0RE0LD_0LE1RF_0RA---_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_10232_02 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1RB_0LE0RD_0RE1LF_0LA---_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1LB_0RE0LD_0LE1RF_0RA---_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_10232_03 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1RB_0LE0RD_0RE1LF_0LA---_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1LB_0RE0LD_0LE1RF_0RA---_0RB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_10232_04 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1RB_0LE0RE_0RE1LF_0LA---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1LB_0RE0LE_0LE1RF_0RA---_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_10232_05 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1RB_0LE0RE_0RE1LF_0LA---_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1LB_0RE0LE_0LE1RF_0RA---_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_10232_06 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1RB_0LE0RE_0RE1LF_0LA---_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1LB_0RE0LE_0LE1RF_0RA---_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_10232_07 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1RB_0LE0RE_0RE1LF_0LA---_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1LB_0RE0LE_0LE1RF_0RA---_0RB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_10232_08 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1RB_0LE0RE_0RF1LC_0LA1RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1LB_0RE0LE_0LF1RC_0RA1LF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10232_09 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1RB_0LE0RE_0RF1RF_0LA---_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1LB_0RE0LE_0LF1LF_0RA---_0RB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10232_10 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1RB_0LE0RE_0RF1RF_0LA---_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1LB_0RE0LE_0LF1LF_0RA---_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10232_11 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1RB_0LE0RE_0RF1RF_0LA---_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1LB_0RE0LE_0LF1LF_0RA---_0RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10232_12 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1RB_0LE0RE_1RB1LF_0LB0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1LB_0RE0LE_1LB1RF_0RB0LA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10232_13 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1RB_0LE0RE_1RB1LF_0LB1RA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1LB_0RE0LE_1LB1RF_0RB1LA_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10232_14 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1RB_0LE0RE_1RB1LF_0RA1LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1LB_0RE0LE_1LB1RF_0LA1RA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
