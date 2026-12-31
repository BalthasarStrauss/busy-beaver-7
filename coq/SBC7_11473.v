(* SBC7_11473.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11473) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11473_00 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA---_0RE0LF_1LF0RF_0LB1RC_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RG_0RA---_0LE0RF_1RF0LF_0RB1LC_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11473_01 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA---_0RE0LF_1LF0RF_0LB1RD_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RG_0RA---_0LE0RF_1RF0LF_0RB1LD_0RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11473_02 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA---_0RE0LF_1LF1RD_0LB0RB_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RG_0RA---_0LE0RF_1RF1LD_0RB0LB_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11473_03 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA---_1LE0RE_0LB1RF_0RD0LE_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RG_0RA---_1RE0LE_0RB1LF_0LD0RE_0RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11473_04 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA0LF_0RE---_1LF0RF_0LB1LD_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RG_0RA0RF_0LE---_1RF0LF_0RB1RD_0RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11473_05 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA0LF_0RE---_1LF0RF_0LB1LD_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RG_0RA0RF_0LE---_1RF0LF_0RB1RD_0RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11473_06 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA0LF_0RE---_1LF0RF_0LB1RC_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RG_0RA0RF_0LE---_1RF0LF_0RB1LC_0RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11473_07 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA0LF_0RE---_1LF0RF_0LB1RC_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RG_0RA0RF_0LE---_1RF0LF_0RB1LC_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11473_08 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA0LF_0RE---_1LF0RF_0LB1RD_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RG_0RA0RF_0LE---_1RF0LF_0RB1LD_0RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11473_09 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA0LF_0RE---_1LF0RF_0LB1RD_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RG_0RA0RF_0LE---_1RF0LF_0RB1LD_0RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11473_10 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA0LF_0RE---_1LF0RF_0LB1RD_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RG_0RA0RF_0LE---_1RF0LF_0RB1LD_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11473_11 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA0LF_0RE---_1LF0RF_0LB1RD_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RG_0RA0RF_0LE---_1RF0LF_0RB1LD_0RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_11473_12 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA0RD_1RE---_1LF0RB_1RA0LB_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_11473_13 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA0RD_1RE---_1LF0RB_1RC0LB_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11473_14 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA1LG_0RE0LF_1LF1RC_0LB---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RG_0RA1RG_0LE0RF_1RF1LC_0RB---_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
