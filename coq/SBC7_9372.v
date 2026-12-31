(* SBC7_9372.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9372) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_9372_00 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA1LD_1LD1LB_0LA1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA1RD_1RD1RB_0RA1LB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_9372_01 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA1LD_1RD0LB_0LA1RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA1RD_1LD0RB_0RA1LB_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9372_02 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0RE---_0LB1LF_0LA0RD_0RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0LE---_0RB1RF_0RA0LD_0LG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9372_03 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0RE0LF_0LB1LF_0LA0RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0LE0RF_0RB1RF_0RA0LD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9372_04 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0RE0LF_0LB1LF_0LA0RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0LE0RF_0RB1RF_0RA0LD_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_9372_05 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0RE0LF_0LB1LF_0LA0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0LE0RF_0RB1RF_0RA0LF_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C G F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_9372_06 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0RE0LF_0LB1LF_0LA1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0LE0RF_0RB1RF_0RA1LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9372_07 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0RE0LF_0LB1LF_0LA1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0LE0RF_0RB1RF_0RA1LB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9372_08 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RG_0LA---_0LF1RB_0RC0LD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LG_0RA---_0RF1LB_0LC0RD_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9372_09 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RG_0LA---_0LF1RB_0RC0LD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LG_0RA---_0RF1LB_0LC0RD_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9372_10 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RG_0LA---_0LF1RB_0RC0LD_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LG_0RA---_0RF1LB_0LC0RD_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9372_11 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RG_0LA---_0LF1RG_0RC0LD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LG_0RA---_0RF1LG_0LC0RD_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9372_12 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RG_0LA0LD_0LF---_1LC1RC_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LG_0RA0RD_0RF---_1RC1LC_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9372_13 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RG_0LA1LC_1LF---_1RF0LD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LG_0RA1RC_1RF---_1LF0RD_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_9372_14 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RG_1LA1LA_0LF---_1LD0LG_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LG_1RA1RA_0RF---_1RD0RG_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.
