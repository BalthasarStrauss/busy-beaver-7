(* SBC7_4563.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4563) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4563_00 : ~halts (TM_from_str "1RB0LG_1RC1LF_0RD1RE_1LE1RC_0LB1LA_1LE0RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RF_0LD1LE_1RE1LC_0RB1RA_1RE0LD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_4563_01 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD0RB_0LA0LE_1LE1LC_1RA0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RF_1RD0LB_0RA0RE_1RE1RC_1LA0RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4563_02 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD0RB_1RC0LE_1LA0RF_0RC1LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RF_1RD0LB_1LC0RE_1RA0LF_0LC1RD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4563_03 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD0RB_1RC0LE_1LA1LC_0RC0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RF_1RD0LB_1LC0RE_1RA1RC_0LC0LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4563_04 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD0RB_1RC0LE_1LA1LC_0RC1LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RF_1RD0LB_1LC0RE_1RA1RC_0LC1RD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4563_05 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD1LE_0LE0LC_0LA1RB_---0RE_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RF_1RD1RE_0RE0RC_0RA1LB_---0LE_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4563_06 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD1LF_0LF0LE_---1LF_0LA0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RF_1RD1RF_0RF0RE_---1RF_0RA0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_4563_07 : ~halts (TM_from_str "1RB0LG_1RC1LF_1RD0LD_0RE0RC_0RF---_1LG1LB_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RF_1LD0RD_0LE0LC_0LF---_1RG1RB_1RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_4563_08 : ~halts (TM_from_str "1RB0LG_1RC1LF_1RD1LC_1RE1RE_1LF0RB_0RD0LA_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_4563_09 : ~halts (TM_from_str "1RB0LG_1RC1LF_1RD1RG_1LE0RG_0RA0LB_0LD1RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4563_10 : ~halts (TM_from_str "1RB0LG_1RC1LG_1LD1LF_0LF0LE_---1LF_0LA1RB_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RG_1RD1RF_0RF0RE_---1RF_0RA1LB_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4563_11 : ~halts (TM_from_str "1RB0LG_1RC1LG_1LD1RD_0RF0LE_1RA1LD_1RA0RB_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_4563_12 : ~halts (TM_from_str "1RB0LG_1RC1RA_0LD---_1RF0LE_1LG0RD_0RB0RE_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LA_0RD---_1LF0RE_1RG0LD_0LB0LE_1RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=011011 d1a=011 *)
Lemma sbc7_4563_13 : ~halts (TM_from_str "1RB0LG_1RC1RA_0RD0RB_1LE1RA_0LF0RE_0LA1LD_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4563_14 : ~halts (TM_from_str "1RB0LG_1RC1RA_0RD0RF_1RE1LG_0LF---_0RA0LG_1LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
