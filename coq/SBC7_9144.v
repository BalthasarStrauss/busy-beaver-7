(* SBC7_9144.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9144) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9144_00 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RB_0LA0LB_1RF1RE_---1LD_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LB_0RA0RB_1LF1LE_---1RD_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9144_01 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RB_0LA0LD_1LF---_0RB1RD_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LB_0RA0RD_1RF---_0LB1LD_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9144_02 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RB_0LA0LD_1LF---_1LC1RD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LB_0RA0RD_1RF---_1RC1LD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9144_03 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RB_0LA0LD_1LF---_1LC1RD_0RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LB_0RA0RD_1RF---_1RC1LD_0LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9144_04 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RB_0LA0LD_1LF---_1LC1RD_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LB_0RA0RD_1RF---_1RC1LD_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9144_05 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RB_0LA0LD_1LF0LB_0LA1RD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LB_0RA0RD_1RF0RB_0RA1LD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9144_06 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RB_0LA0LD_1LF0LB_0RE1RD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LB_0RA0RD_1RF0RB_0LE1LD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9144_07 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RB_0LA0LD_1LF1LB_0LA1RD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LB_0RA0RD_1RF1RB_0RA1LD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9144_08 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RB_0LA0LG_0LF1RD_0RC0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LB_0RA0RG_0RF1LD_0LC0RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9144_09 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RB_0LA0LG_1LF---_1LC0RD_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LB_0RA0RG_1RF---_1RC0LD_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9144_10 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RB_0LA0RA_0LF---_1LC0LD_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LB_0RA0LA_0RF---_1RC0RD_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9144_11 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RB_0LA0RC_0LF0LB_0RC0LD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LB_0RA0LC_0RF0RB_0LC0RD_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9144_12 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RB_0LA0RC_0LF1LB_0RC0LD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LB_0RA0LC_0RF1RB_0LC0RD_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9144_13 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RB_0LA0RD_0LF---_1LC0LD_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LB_0RA0LD_0RF---_1RC0RD_0LF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9144_14 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RB_0LA0RD_0LF---_1LC0LD_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LB_0RA0LD_0RF---_1RC0RD_1LC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
