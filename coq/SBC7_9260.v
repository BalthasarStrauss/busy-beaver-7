(* SBC7_9260.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9260) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9260_00 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA---_0LF0RG_1LC0LD_0RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA---_0RF0LG_1RC0RD_0LF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9260_01 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA---_0LF1LB_0RC0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA---_0RF1RB_0LC0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9260_02 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA---_0LF1LD_0RC0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA---_0RF1RD_0LC0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9260_03 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA---_0LF1LF_0RC0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA---_0RF1RF_0LC0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9260_04 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA---_0LF1RB_0RC0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA---_0RF1LB_0LC0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9260_05 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA---_0LF1RG_1LA0LD_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA---_0RF1LG_1RA0RD_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9260_06 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA---_0LF1RG_1LA0LD_0RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA---_0RF1LG_1RA0RD_0LG1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9260_07 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA---_0LF1RG_1LA0LD_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA---_0RF1LG_1RA0RD_1LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9260_08 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA---_0LF1RG_1LA0LD_1RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA---_0RF1LG_1RA0RD_1LG1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9260_09 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA0LD_1LF0RC_1LA1RD_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA0RD_1RF0LC_1RA1LD_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9260_10 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA0LD_1LF0RC_1LA1RD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA0RD_1RF0LC_1RA1LD_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9260_11 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA0RB_0LF---_1LC0LD_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA0LB_0RF---_1RC0RD_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9260_12 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA0RB_0LF---_1LC0LD_1LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA0LB_0RF---_1RC0RD_1RG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9260_13 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA0RB_0LF0RD_1LC0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA0LB_0RF0LD_1RC0RD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9260_14 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_0LA0RC_0LF1LB_0RC0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_0RA0LC_0RF1RB_0LC0RD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
