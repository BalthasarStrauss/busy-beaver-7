(* SBC7_4605.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4605) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4605_00 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0LG_0LE1LG_1RB1LF_0LB1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0RG_0RE1RG_1LB1RF_0RB1RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4605_01 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0LG_0LE1LG_1RB1LF_0LB1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0RG_0RE1RG_1LB1RF_0RB1RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4605_02 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0LG_0LE1RF_0RF1LC_0LA0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0RG_0RE1LF_0LF1RC_0RA0RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4605_03 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0RA_0LE0LC_1RB0LF_1LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0LA_0RE0RC_1LB0RF_1RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4605_04 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0RA_0LE0LC_1RB0LF_1LC0LG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0LA_0RE0RC_1LB0RF_1RC0RG_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4605_05 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0RA_0LE0LC_1RB0LF_1LC1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0LA_0RE0RC_1LB0RF_1RC1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4605_06 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0RA_0LE0LC_1RB0LF_1LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0LA_0RE0RC_1LB0RF_1RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4605_07 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0RA_0LE0LC_1RB0LF_1LC1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0LA_0RE0RC_1LB0RF_1RC1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4605_08 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0RA_0LE0LC_1RB0LF_1LC1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0LA_0RE0RC_1LB0RF_1RC1RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4605_09 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0RA_0LE0LC_1RB0LF_1LC1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0LA_0RE0RC_1LB0RF_1RC1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4605_10 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0RA_0LE0LC_1RB0LF_1LG0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0LA_0RE0RC_1LB0RF_1RG0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4605_11 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0RA_0LE0LC_1RB0LF_1LG0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0LA_0RE0RC_1LB0RF_1RG0LE_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4605_12 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0RA_0LE0LC_1RB0LF_1LG1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0LA_0RE0RC_1LB0RF_1RG1RB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4605_13 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0RA_0LE0LC_1RB0LF_1LG1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0LA_0RE0RC_1LB0RF_1RG1RC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4605_14 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0RA_0LE0LC_1RB0LF_1LG1LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0LA_0RE0RC_1LB0RF_1RG1RC_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.
