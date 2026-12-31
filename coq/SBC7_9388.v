(* SBC7_9388.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9388) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9388_00 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RF_0LA0RA_0LB0LG_0RC0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LF_0RA0LA_0RB0RG_0LC0RD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9388_01 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RF_0LA0RA_0LB1LB_0RC0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LF_0RA0LA_0RB1RB_0LC0RD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9388_02 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RF_0LA0RA_0LB1LB_0RE0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LF_0RA0LA_0RB1RB_0LE0RD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_9388_03 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RF_0LA0RA_0LB1LD_0RC0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LF_0RA0LA_0RB1RD_0LC0RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F A B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9388_04 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RF_0LA0RA_0LB1LF_0RC0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LF_0RA0LA_0RB1RF_0LC0RD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9388_05 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RF_0LA0RA_0LF0RB_0RC0LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LF_0RA0LA_0RF0LB_0LC0RD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9388_06 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RF_0LA0RA_0LF0RB_0RC0LD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LF_0RA0LA_0RF0LB_0LC0RD_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9388_07 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RF_0LA0RA_0LF0RB_0RC0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LF_0RA0LA_0RF0LB_0LC0RD_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9388_08 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RF_0LA0RA_0LF1RB_0RC0LD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LF_0RA0LA_0RF1LB_0LC0RD_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_9388_09 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RF_0LA0RA_1LD0LB_0RC0LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LF_0RA0LA_1RD0RB_0LC0RD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_9388_10 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RF_0LA0RA_1LD0LB_0RC0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LF_0RA0LA_1RD0RB_0LC0RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_9388_11 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RF_0LA0RA_1LD1LB_0RC0LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LF_0RA0LA_1RD1RB_0LC0RD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_9388_12 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RF_0LA0RA_1LD1LB_0RC0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LF_0RA0LA_1RD1RB_0LC0RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9388_13 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RF_0LA0RB_0LA1LA_0RD0LA_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9388_14 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RF_0LA0RB_0LA1LB_1RB0LA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
