(* SBC7_4283.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4283) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_4283_00 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LD1RC_1RE0LB_1RG0RF_0RA---_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_4283_01 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LD1RC_1RE0LB_1RG0RF_0RA---_0LE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_4283_02 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LD1RC_1RE0LB_1RG0RF_0RA---_0LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_4283_03 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LD1RC_1RF1LE_0RF1RA_0RA1RA_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4283_04 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LE0LD_1LC1RF_1LA0LF_0RE0RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RE0RD_1RC1LF_1RA0RF_0LE0LB_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat D C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4283_05 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LE0LD_1LC1RF_1LA0LF_0RE1LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RE0RD_1RC1LF_1RA0RF_0LE1RE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat D C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4283_06 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LE0LD_1RA0LC_0RF---_0RB1RG_1LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4283_07 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LE0RD_1RC1LB_0RD0LF_1LA---_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RE0LD_1LC1RB_0LD0RF_1RA---_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4283_08 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LE0RD_1RC1LB_0RD0LF_1LA---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RE0LD_1LC1RB_0LD0RF_1RA---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4283_09 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LE0RD_1RC1LB_0RD0LF_1LA---_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RE0LD_1LC1RB_0LD0RF_1RA---_0RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4283_10 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LE0RD_1RC1LB_1RB0LF_1LA---_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RE0LD_1LC1RB_1LB0RF_1RA---_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4283_11 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LE0RD_1RC1LB_1RB0LF_1LA---_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RE0LD_1LC1RB_1LB0RF_1RA---_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4283_12 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LE0RD_1RC1LB_1RB0LF_1LA---_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RE0LD_1LC1RB_1LB0RF_1RA---_0RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4283_13 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LF0RD_1RE0LC_0RB0RA_0LD1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RF0LD_1LE0RC_0LB0LA_0RD1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4283_14 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LF0RD_1RE0LC_0RB0RA_0RA1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RF0LD_1LE0RC_0LB0LA_0LA1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
