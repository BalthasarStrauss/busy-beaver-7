(* SBC7_9277.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9277) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9277_00 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RG_0LA---_0LF0RB_1LC0LD_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LG_0RA---_0RF0LB_1RC0RD_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9277_01 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RG_0LA---_0LF0RB_1LC0LG_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LG_0RA---_0RF0LB_1RC0RG_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9277_02 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RG_0LA---_0LF0RC_1LC0LG_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LG_0RA---_0RF0LC_1RC0RG_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9277_03 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RG_0LA---_0LF1LA_0RC0LD_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LG_0RA---_0RF1RA_0LC0RD_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9277_04 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RG_0LA---_0LF1LA_0RC0LD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LG_0RA---_0RF1RA_0LC0RD_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9277_05 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RG_0LA---_0LF1RB_0RC0LD_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LG_0RA---_0RF1LB_0LC0RD_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9277_06 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RG_0LA---_0LF1RB_0RC0LD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LG_0RA---_0RF1LB_0LC0RD_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9277_07 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RG_0LA---_0LF1RB_0RC0LD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LG_0RA---_0RF1LB_0LC0RD_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9277_08 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RG_0LA---_0LF1RB_0RC0LD_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LG_0RA---_0RF1LB_0LC0RD_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9277_09 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RG_0LA---_0LF1RB_0RC0LD_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LG_0RA---_0RF1LB_0LC0RD_0RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9277_10 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RG_0LA---_0LF1RB_0RC0LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LG_0RA---_0RF1LB_0LC0RG_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9277_11 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RG_0LA---_0LF1RG_0RC0LD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LG_0RA---_0RF1LG_0LC0RD_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9277_12 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RG_0LA0LD_1LF---_1LC1RD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LG_0RA0RD_1RF---_1RC1LD_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9277_13 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RG_0LA1LC_0LF---_1RC0LD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD0LG_0RA1RC_0RF---_1LC0RD_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9277_14 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD1RF_0LA0RA_0LF0LG_0RC0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD1LF_0RA0LA_0RF0RG_0LC0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
