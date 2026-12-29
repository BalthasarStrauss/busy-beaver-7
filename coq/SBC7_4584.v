(* SBC7_4584.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4584) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4584_00 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LD0RD_1RE0LF_1LE1LF_0LG1RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LA_1RD0LD_1LE0RF_1RE1RF_0RG1LB_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=101110 d1a=- *)
Lemma sbc7_4584_01 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LD1LC_0LE1LG_1LF0RC_1RB0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LA_1RD1RC_0RE1RG_1RF0LC_1LB0RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F C (@nil Sym) (@nil Sym) [1;0;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;1;0] [1;0;0;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=101110 d1a=- *)
Lemma sbc7_4584_02 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LD1LC_0LE1LG_1LF0RC_1RB0LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LA_1RD1RC_0RE1RG_1RF0LC_1LB0RB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F C (@nil Sym) (@nil Sym) [1;0;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;1;0] [1;0;0;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=101110 d1a=- *)
Lemma sbc7_4584_03 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LD1LC_1LE0RA_0RE0LF_1LG---_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LA_1RD1RC_1RE0LA_0LE0RF_1RG---_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G C (@nil Sym) (@nil Sym) [1;0;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;1;0] [1;0;0;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=101110 d1a=- *)
Lemma sbc7_4584_04 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LD1LC_1LE0RB_0RE0LF_1LG---_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LA_1RD1RC_1RE0LB_0LE0RF_1RG---_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G C (@nil Sym) (@nil Sym) [1;0;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;1;0] [1;0;0;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4584_05 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LD1RC_1RB0LE_1LF0RA_1LD0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LA_1RD1LC_1LB0RE_1RF0LA_1RD0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4584_06 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LD1RC_1RB0LE_1LF0RD_1LD0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LA_1RD1LC_1LB0RE_1RF0LD_1RD0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4584_07 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LD1RD_1LE0LG_1RB0LF_0RB0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LA_1RD1LD_1RE0RG_1LB0RF_0LB0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4584_08 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LE0RD_1LB0LB_1RA0LF_1LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LA_1RE0LD_1RB0RB_1LA0RF_1RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4584_09 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LE0RD_1LB0LB_1RB0LF_1LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LA_1RE0LD_1RB0RB_1LB0RF_1RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=101110 d1a=- *)
Lemma sbc7_4584_10 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LE1LD_1LE---_0LF0RA_1LG0RC_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LA_1RE1RD_1RE---_0RF0LA_1RG0LC_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G C (@nil Sym) (@nil Sym) [1;0;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;1;0] [1;0;0;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=101110 d1a=- *)
Lemma sbc7_4584_11 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LE1LD_1LE---_0LF0RA_1LG0RD_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LA_1RE1RD_1RE---_0RF0LA_1RG0LD_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G C (@nil Sym) (@nil Sym) [1;0;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;1;0] [1;0;0;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=101110 d1a=- *)
Lemma sbc7_4584_12 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LE1LD_1LE---_0LF0RB_1LG0RC_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LA_1RE1RD_1RE---_0RF0LB_1RG0LC_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G C (@nil Sym) (@nil Sym) [1;0;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;1;0] [1;0;0;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=101110 d1a=- *)
Lemma sbc7_4584_13 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LE1LD_1LE---_0LF0RB_1LG0RD_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LA_1RE1RD_1RE---_0RF0LB_1RG0LD_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G C (@nil Sym) (@nil Sym) [1;0;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;1;0] [1;0;0;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4584_14 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RA1RD_1LE0LG_1RB0LF_1LD0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LA_1LA1LD_1RE0RG_1LB0RF_1RD0LC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
