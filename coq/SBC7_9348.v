(* SBC7_9348.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9348) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9348_00 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA0LD_0LB1LB_0RD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA0RD_0RB1RB_0LD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9348_01 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA0LD_0LB1LG_0RD0RC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA0RD_0RB1RG_0LD0LC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9348_02 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA0LD_0LB1LG_0RD0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA0RD_0RB1RG_0LD0LC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9348_03 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA0LD_0LB1LG_0RD0RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA0RD_0RB1RG_0LD0LC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9348_04 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA0LD_0LB1LG_0RD0RC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA0RD_0RB1RG_0LD0LC_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9348_05 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA0LD_0LB1RB_0RD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA0RD_0RB1LB_0LD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9348_06 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA0LD_0RB---_1LG0LE_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA0RD_0LB---_1RG0RE_1RC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9348_07 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA0LD_0RB---_1LG0RC_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA0RD_0LB---_1RG0LC_1RC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_9348_08 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA0LG_0LB0RC_0LD0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA0RG_0RB0LC_0RD0LC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_9348_09 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA0LG_0LB1RB_0LD0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA0RG_0RB1LB_0RD0LC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_9348_10 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA0LG_0LB1RB_0LD0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA0RG_0RB1LB_0RD0LC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_9348_11 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA0LG_0LB1RB_0LD0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA0RG_0RB1LB_0RD0LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_9348_12 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA0LG_0LB1RB_0LD0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA0RG_0RB1LB_0RD0LE_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9348_13 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA0RB_0RB---_0LG0RD_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA0LB_0LB---_0RG0LD_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9348_14 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_0LA0RE_0RB---_0LG1RF_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_0RA0LE_0LB---_0RG1LF_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
