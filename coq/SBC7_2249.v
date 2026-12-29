(* SBC7_2249.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2249) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2249_00 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RB0LD_1LE0RF_1LF0LG_1RB0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LB0RD_1RE0LF_1RF0RG_1LB0RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2249_01 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RB0LD_1LE1RA_1RB0LF_1LD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LB0RD_1RE1LA_1LB0RF_1RD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2249_02 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RB0LD_1LE1RA_1RB0LF_1LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LB0RD_1RE1LA_1LB0RF_1RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2249_03 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RB0LD_1LE1RA_1RB0LF_1LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LB0RD_1RE1LA_1LB0RF_1RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2249_04 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RB0LD_1LE1RA_1RB0LF_1LD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LB0RD_1RE1LA_1LB0RF_1RD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2249_05 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RB0LD_1LE1RA_1RB0LF_1LD1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LB0RD_1RE1LA_1LB0RF_1RD1RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2249_06 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RB0LD_1LE1RA_1RB0LF_1LD1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LB0RD_1RE1LA_1LB0RF_1RD1RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2249_07 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RB0LD_1LE1RA_1RB0LF_1LD1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LB0RD_1RE1LA_1LB0RF_1RD1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2249_08 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RB0LD_1LE1RG_1RB0LF_1LD0LC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LB0RD_1RE1LG_1LB0RF_1RD0RC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2249_09 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RB0LD_1LE1RG_1RB0LF_1LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LB0RD_1RE1LG_1LB0RF_1RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2249_10 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RB0LD_1LE1RG_1RB0LF_1LD0RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LB0RD_1RE1LG_1LB0RF_1RD0LE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2249_11 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RB0LD_1LE1RG_1RB0LF_1LD1LB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LB0RD_1RE1LG_1LB0RF_1RD1RB_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2249_12 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RB0LD_1LE1RG_1RB0LF_1LD1LC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LB0RD_1RE1LG_1LB0RF_1RD1RC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2249_13 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RB0LD_1LE1RG_1RF0LF_1LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LB0RD_1RE1LG_1LF0RF_1RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2249_14 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RG0LD_1LE1RA_1RB0LF_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LG0RD_1RE1LA_1LB0RF_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
