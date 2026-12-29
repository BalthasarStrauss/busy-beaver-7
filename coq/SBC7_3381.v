(* SBC7_3381.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3381) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3381_00 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD0RF_0LA0LG_1RA1LC_0LE1RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD0LF_0RA0RG_1LA1RC_0RE1LA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3381_01 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD0RF_0LE---_1LA0LC_1RG1RB_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_3381_02 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LA_1RD0LC_1LC0RB_0RE0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RA_1LD0RC_1RC0LB_0LE0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_3381_03 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LA_1RD0LC_1LD0RA_0RG---_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_3381_04 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LA_1RD0LC_1LD0RA_0RG---_1RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_3381_05 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LA_1RD0LC_1LD0RA_0RG---_1RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_3381_06 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LA_1RD0LC_1LD0RA_0RG---_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_3381_07 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LA_1RD0LC_1LD0RA_0RG---_1RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_3381_08 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LA_1RD0LC_1LD0RA_0RG---_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=11 *)
Lemma sbc7_3381_09 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LC_1LA0LD_1RC0LG_0RE0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RC_1RA0RD_1LC0RG_0LE0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=11 *)
Lemma sbc7_3381_10 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LC_1LA0LD_1RC0LG_0RE1LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RC_1RA0RD_1LC0RG_0LE1RF_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=1 *)
Lemma sbc7_3381_11 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LC_1LA0LD_1RC0LG_0RE1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RC_1RA0RD_1LC0RG_0LE1LB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=1 *)
Lemma sbc7_3381_12 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LC_1LA0LD_1RC1LG_0RE1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RC_1RA0RD_1LC1RG_0LE1LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_3381_13 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LC_1LA0RE_0LB0LG_1LE0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RC_1RA0LE_0RB0RG_1RE0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_3381_14 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LC_1LA0RE_0LB1LG_1LE1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RC_1RA0LE_0RB1RG_1RE1LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.
