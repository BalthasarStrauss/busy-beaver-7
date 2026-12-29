(* SBC7_3126.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3126) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3126_00 : ~halts (TM_from_str "1RB0LE_0LC0RF_0RB1RD_1LA0LG_1LD0RC_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_0LB1LD_1RA0RG_1RD0LC_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3126_01 : ~halts (TM_from_str "1RB0LE_0LC0RF_0RB1RD_1LA0LG_1LD0RF_1RB1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_0LB1LD_1RA0RG_1RD0LF_1LB1RC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3126_02 : ~halts (TM_from_str "1RB0LE_0LC0RF_0RB1RD_1LA0LG_1LD1LC_1RB0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_0LB1LD_1RA0RG_1RD1RC_1LB0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3126_03 : ~halts (TM_from_str "1RB0LE_0LC0RF_0RB1RD_1LA0LG_1LD1LC_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_0LB1LD_1RA0RG_1RD1RC_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3126_04 : ~halts (TM_from_str "1RB0LE_0LC0RF_0RD0LB_1LE1RC_0LF1RG_1RC1LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_0LD0RB_1RE1LC_0RF1LG_1LC1RD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3126_05 : ~halts (TM_from_str "1RB0LE_0LC0RF_0RE1RD_1LA0LG_1LD0RA_1RB1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_0LE1LD_1RA0RG_1RD0LA_1LB1RC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3126_06 : ~halts (TM_from_str "1RB0LE_0LC0RF_0RE1RD_1LA0LG_1LD0RF_1RB1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_0LE1LD_1RA0RG_1RD0LF_1LB1RC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3126_07 : ~halts (TM_from_str "1RB0LE_0LC0RF_0RF1RD_1LA0LG_1LD0RA_1RB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_0LF1LD_1RA0RG_1RD0LA_1LB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3126_08 : ~halts (TM_from_str "1RB0LE_0LC0RF_0RF1RD_1LA0LG_1LD0RB_1RB0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_0LF1LD_1RA0RG_1RD0LB_1LB0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3126_09 : ~halts (TM_from_str "1RB0LE_0LC0RF_0RF1RD_1LA0LG_1LD0RB_1RB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_0LF1LD_1RA0RG_1RD0LB_1LB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3126_10 : ~halts (TM_from_str "1RB0LE_0LC0RF_0RF1RD_1LA0LG_1LD0RB_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_0LF1LD_1RA0RG_1RD0LB_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3126_11 : ~halts (TM_from_str "1RB0LE_0LC0RF_0RF1RD_1LA0LG_1LD0RC_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_0LF1LD_1RA0RG_1RD0LC_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3126_12 : ~halts (TM_from_str "1RB0LE_0LC0RF_0RF1RD_1LA0LG_1LD0RF_1RB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_0LF1LD_1RA0RG_1RD0LF_1LB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3126_13 : ~halts (TM_from_str "1RB0LE_0LC0RF_0RF1RD_1LA0LG_1LD1LC_1RB0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_0LF1LD_1RA0RG_1RD1RC_1LB0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3126_14 : ~halts (TM_from_str "1RB0LE_0LC0RF_0RF1RD_1LA0LG_1LD1LC_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_0LF1LD_1RA0RG_1RD1RC_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
