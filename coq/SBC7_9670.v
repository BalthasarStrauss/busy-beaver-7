(* SBC7_9670.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9670) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9670_00 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA0RG_0LD1LE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA0LG_0RD1RE_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9670_01 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA0RG_0LD1LE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA0LG_0RD1RE_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9670_02 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA0RG_0LD1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA0LG_0RD1RE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9670_03 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA0RG_0LD1LG_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA0LG_0RD1RG_0LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9670_04 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA0RG_0LD1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA0LG_0RD1RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9670_05 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA1LG_0LD1LD_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA1RG_0RD1RD_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9670_06 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA1LG_0LD1LE_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA1RG_0RD1RE_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9670_07 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA1LG_0LD1LG_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA1RG_0RD1RG_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9670_08 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA1RG_0LD1LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA1LG_0RD1RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9670_09 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LG_0LA---_0LD1LD_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RG_0RA---_0RD1RD_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9670_10 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LG_0LA---_0LD1LE_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RG_0RA---_0RD1RE_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9670_11 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LG_0LA---_0LD1LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RG_0RA---_0RD1RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9670_12 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LG_0LA0RD_1LE1LD_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RG_0RA0LD_1RE1RD_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9670_13 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LG_0LA1LC_0LD0RE_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RG_0RA1RC_0RD0LE_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9670_14 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LG_0LA1LE_0LD1RE_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RG_0RA1RE_0RD1LE_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
