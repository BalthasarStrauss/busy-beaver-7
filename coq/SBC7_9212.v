(* SBC7_9212.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9212) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9212_00 : ~halts (TM_from_str "1RB1LE_0RC0RC_1LD1RG_0LA---_0LF1LB_0RC0LD_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_1RD1LG_0RA---_0RF1RB_0LC0RD_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9212_01 : ~halts (TM_from_str "1RB1LE_0RC0RC_1LD1RG_0LA---_0LF1LD_0RC0LD_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_1RD1LG_0RA---_0RF1RD_0LC0RD_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9212_02 : ~halts (TM_from_str "1RB1LE_0RC0RC_1LD1RG_0LA---_0LF1LF_0RC0LD_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_1RD1LG_0RA---_0RF1RF_0LC0RD_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9212_03 : ~halts (TM_from_str "1RB1LE_0RC0RC_1LD1RG_0LA---_0LF1LG_0RC0LD_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_1RD1LG_0RA---_0RF1RG_0LC0RD_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9212_04 : ~halts (TM_from_str "1RB1LE_0RC0RC_1LD1RG_0LA---_0LF1RG_0RC0LD_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_1RD1LG_0RA---_0RF1LG_0LC0RD_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9212_05 : ~halts (TM_from_str "1RB1LE_0RC0RC_1LD1RG_0LA0LD_1LF---_1LC1RD_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_1RD1LG_0RA0RD_1RF---_1RC1LD_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9212_06 : ~halts (TM_from_str "1RB1LE_0RC0RC_1LD1RG_0LA1LC_0LF---_1RC0LD_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_1RD1LG_0RA1RC_0RF---_1LC0RD_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_9212_07 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD---_1LA0RF_0LD0LB_1RG0LE_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD---_1RA0LF_0RD0RB_1LG0RE_0LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_9212_08 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD---_1LA0RF_0LD0RE_1RG0LE_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD---_1RA0LF_0RD0LE_1LG0RE_0LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_9212_09 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD---_1LA0RF_0LD1RD_1RG0LE_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD---_1RA0LF_0RD1LD_1LG0RE_0LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_9212_10 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD0LB_1LA1RF_0LD1LG_0RB0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_9212_11 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD0RB_0RE1RE_1LF0LG_0RE1RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_9212_12 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD0RB_0RE1RG_1LD0LF_0LA---_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_9212_13 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD0RB_0RE1RG_1LD0LF_0LA---_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_9212_14 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD0RB_0RE1RG_1LD0LF_0LA---_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.
