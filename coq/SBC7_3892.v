(* SBC7_3892.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3892) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3892_00 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD0RA_1RE1LG_1LF0LC_1RC0RD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3892_01 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1LA_1RE0LF_1LA---_1LG1LE_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LB_0RD1RA_1LE0RF_1RA---_1RG1RE_0LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3892_02 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1LA_1RE0LF_1LA---_1LG1LE_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LB_0RD1RA_1LE0RF_1RA---_1RG1RE_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3892_03 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1LA_1RE0LF_1LA0LC_1LE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LB_0RD1RA_1LE0RF_1RA0RC_1RE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3892_04 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1LA_1RE0LF_1LA0LC_1LE1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LB_0RD1RA_1LE0RF_1RA0RC_1RE1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3892_05 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1LA_1RE0LF_1LA0LC_1LE1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LB_0RD1RA_1LE0RF_1RA0RC_1RE1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3892_06 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1LA_1RE0LF_1LA0LC_1LE1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LB_0RD1RA_1LE0RF_1RA0RC_1RE1RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3892_07 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1LA_1RE0LF_1LA0LG_1LE0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LB_0RD1RA_1LE0RF_1RA0RG_1RE0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3892_08 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1LA_1RE0LF_1LA0LG_1LE0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LB_0RD1RA_1LE0RF_1RA0RG_1RE0LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3892_09 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1LA_1RE0LG_1LA0LC_1LE0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LB_0RD1RA_1LE0RG_1RA0RC_1RE0LA_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3892_10 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1LA_1RE0LG_1LA0LC_1LE0RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LB_0RD1RA_1LE0RG_1RA0RC_1RE0LB_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3892_11 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1LA_1RE1LG_1LA0LC_1LE0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LB_0RD1RA_1LE1RG_1RA0RC_1RE0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3892_12 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1LA_1RE1LG_1LA0LC_1LE0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LB_0RD1RA_1LE1RG_1RA0RC_1RE0LB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3892_13 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1LG_1RE0LF_1LA0LC_1LE0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LB_0RD1RG_1LE0RF_1RA0RC_1RE0LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3892_14 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1LG_1RE0LF_1LA0LC_1LE0RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LB_0RD1RG_1LE0RF_1RA0RC_1RE0LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
