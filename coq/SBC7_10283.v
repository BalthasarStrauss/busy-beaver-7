(* SBC7_10283.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10283) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10283_00 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD0RB_0RE0LF_1LF1RD_0LA---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD0LB_0LE0RF_1RF1LD_0RA---_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10283_01 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD0RB_0RE0LF_1LF1RD_0LA---_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD0LB_0LE0RF_1RF1LD_0RA---_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10283_02 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD0RB_0RE0LF_1LF1RD_0LA---_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD0LB_0LE0RF_1RF1LD_0RA---_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10283_03 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD0RB_0RE0LF_1LF1RD_0LA---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD0LB_0LE0RF_1RF1LD_0RA---_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10283_04 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD0RB_0RE0LF_1LF1RD_0LA---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD0LB_0LE0RF_1RF1LD_0RA---_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_10283_05 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD0RD_0LE1RB_1RF0LC_1RG---_0LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10283_06 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1RB_0LE0LD_1LA1LC_0LE1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RE1RB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10283_07 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1RB_0LE0LD_1LA1LC_0LE1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RE1LB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_10283_08 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1RB_0LE0LF_1LA1LC_0LE1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD1LB_0RE0RF_1RA1RC_0RE1LB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10283_09 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD---_0RE1LG_1LF0LB_0LA0LF_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LF_1LD---_0LE1RG_1RF0RB_0RA0RF_0RF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10283_10 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD---_0RE1LG_1LF1RD_0LA0LF_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LF_1LD---_0LE1RG_1RF1LD_0RA0RF_0RF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10283_11 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD---_0RE1RF_1LF0LB_0LA0LF_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LF_1LD---_0LE1LF_1RF0RB_0RA0RF_0RF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10283_12 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD0LB_0RE1RB_0LF0RB_1LG---_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10283_13 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD0LB_0RE1RB_0LF0RB_1RG---_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10283_14 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD0LB_0RE1RB_1LA0RB_1LG---_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
