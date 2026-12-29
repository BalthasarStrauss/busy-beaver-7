(* SBC7_4705.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4705) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4705_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LB0LD_1LE1RC_1LF0LG_1RB0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0RB0RD_1RE1LC_1RF0RG_1LB0RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4705_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LB0LD_1LE1RG_1RA0LF_1LD1RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0RB0RD_1RE1LG_1LA0RF_1RD1LC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4705_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LB0LD_1LE1RG_1RB0LF_1LD1RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0RB0RD_1RE1LG_1LB0RF_1RD1LC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4705_03 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LC0LD_1LE1RC_1RA0LF_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0RC0RD_1RE1LC_1LA0RF_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4705_04 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LC0LD_1LE1RC_1RA0LF_1LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0RC0RD_1RE1LC_1LA0RF_1RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4705_05 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LC0LD_1LE1RC_1RB0LF_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0RC0RD_1RE1LC_1LB0RF_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4705_06 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LC0LD_1LE1RC_1RB0LF_1LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0RC0RD_1RE1LC_1LB0RF_1RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4705_07 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LC0LD_1LE1RG_1RA0LF_1LD0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0RC0RD_1RE1LG_1LA0RF_1RD0LA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4705_08 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LC0LD_1LE1RG_1RA0LF_1LD0RE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0RC0RD_1RE1LG_1LA0RF_1RD0LE_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4705_09 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LC0LD_1LE1RG_1RB0LF_1LD0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0RC0RD_1RE1LG_1LB0RF_1RD0LA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4705_10 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LC0LD_1LE1RG_1RB0LF_1LD0RE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0RC0RD_1RE1LG_1LB0RF_1RD0LE_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4705_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LC0LD_1LE1RG_1RF0LF_1LD0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0RC0RD_1RE1LG_1LF0RF_1RD0LA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4705_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LD0LD_1LE0RA_1LF0LG_1RA0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0RD0RD_1RE0LA_1RF0RG_1LA0RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4705_13 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LD0LD_1LE0RA_1LF0LG_1RA0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0RD0RD_1RE0LA_1RF0RG_1LA0RD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4705_14 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LD0LD_1LE0RA_1LF0LG_1RB0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0RD0RD_1RE0LA_1RF0RG_1LB0RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
