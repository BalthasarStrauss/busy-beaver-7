(* SBC7_4005.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4005) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4005_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LB0LD_1LA1RG_1RB0RA_1LD1RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RB0RD_1RA1LG_1LB0LA_1RD1LC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4005_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LB0LD_1LA1RG_1RB0RE_1LD1RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RB0RD_1RA1LG_1LB0LE_1RD1LC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4005_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LB0LD_1LA1RG_1RB1RC_1LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RB0RD_1RA1LG_1LB1LC_1RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4005_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LC0LD_1LA1RC_1RB0RA_1LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RC0RD_1RA1LC_1LB0LA_1RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4005_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LC0LD_1LA1RC_1RB0RE_1LD1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RC0RD_1RA1LC_1LB0LE_1RD1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4005_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LC0LD_1LA1RC_1RB0RG_1LD0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RC0RD_1RA1LC_1LB0LG_1RD0LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4005_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LC0LD_1LA1RC_1RB0RG_1LD0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RC0RD_1RA1LC_1LB0LG_1RD0LE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4005_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LC0LD_1LA1RC_1RB1LG_1LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RC0RD_1RA1LC_1LB1RG_1RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4005_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LC0LD_1LA1RC_1RB1RG_1LD0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RC0RD_1RA1LC_1LB1LG_1RD0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4005_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LC0LD_1LA1RC_1RB1RG_1LD0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RC0RD_1RA1LC_1LB1LG_1RD0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4005_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LC0LD_1LA1RC_1RB1RG_1LD0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RC0RD_1RA1LC_1LB1LG_1RD0LE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4005_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LC0LD_1LA1RC_1RB1RG_1LD0RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RC0RD_1RA1LC_1LB1LG_1RD0LE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4005_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LC0LD_1LA1RC_1RB1RG_1LD1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RC0RD_1RA1LC_1LB1LG_1RD1LG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4005_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LC0LD_1LA1RG_1RB0RA_1LD0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RC0RD_1RA1LG_1LB0LA_1RD0LA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4005_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LC0LD_1LA1RG_1RB0RA_1LD0RE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RC0RD_1RA1LG_1LB0LA_1RD0LE_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
