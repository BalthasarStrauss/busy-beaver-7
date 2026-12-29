(* SBC7_4805.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4805) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4805_00 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE1RA_1RB0LF_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE1LA_1LB0RF_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4805_01 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE1RA_1RB0LF_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE1LA_1LB0RF_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4805_02 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE1RA_1RB0LF_0LC1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE1LA_1LB0RF_0RC1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4805_03 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE1RF_1RA0LG_---0RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE1LF_1LA0RG_---0LA_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4805_04 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE1RF_1RA0LG_---0RA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE1LF_1LA0RG_---0LA_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4805_05 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE1RF_1RA0LG_---0RA_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE1LF_1LA0RG_---0LA_0RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4805_06 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE1RF_1RB0LG_---0RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE1LF_1LB0RG_---0LA_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4805_07 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE1RF_1RB0LG_---0RA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE1LF_1LB0RG_---0LA_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4805_08 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE1RF_1RB0LG_---0RA_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE1LF_1LB0RG_---0LA_0RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4805_09 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE1RF_1RF0LG_---0RA_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE1LF_1LF0RG_---0LA_0RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4805_10 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE1RG_1RF0LF_0LC0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE1LG_1LF0RF_0RC0LA_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4805_11 : ~halts (TM_from_str "1RB0RA_1LC1LD_1LE0RB_0LE1RA_1LF0RG_1RB0LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_1RE0LB_0RE1LA_1RF0LG_1LB0RC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_4805_12 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RA0LD_1LE1RG_0LF0LF_1LB0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_1LA0RD_1RE1LG_0RF0RF_1RB0LA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4805_13 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RB0LD_1LE0RF_1LC0LG_1RA1LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_1LB0RD_1RE0LF_1RC0RG_1LA1RF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4805_14 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RB0LD_1LE1RA_1LF0LG_1LB1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_1LB0RD_1RE1LA_1RF0RG_1RB1RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
