(* SBC7_2335.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2335) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_2335_00 : ~halts (TM_from_str "1RB0LC_1RC0LG_0RD1LE_1LE1RA_1LF0RF_0RB0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_2335_01 : ~halts (TM_from_str "1RB0LC_1RC0LG_0RD1LE_1LE1RA_1LF0RF_1LB0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_2335_02 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LA0RD_1RE0LC_0RG0RF_0LE---_0RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_2335_03 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LA0RD_1RE0LC_0RG0RF_0RB---_0LC1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_2335_04 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LA0RD_1RE0LC_0RG0RF_0RB---_0RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_2335_05 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LA0RD_1RE0LC_0RG0RF_0RB---_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_2335_06 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LA0RD_1RE1RC_0RG0RF_0LE---_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_2335_07 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LA0RD_1RE1RC_0RG0RF_0RB---_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2335_08 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LD0RA_0RB0LE_1LD0LF_1LD---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2335_09 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LD0RA_1RF0LE_1LD0LC_0LF0RB_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_2335_10 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LD0RE_1LB1LC_1RC0LF_0RA---_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RG_1RD0LE_1RB1RC_1LC0RF_0LA---_1RF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_2335_11 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LD0RE_1LB1LC_1RC0LF_0RA---_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RG_1RD0LE_1RB1RC_1LC0RF_0LA---_1RF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_2335_12 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LD0RF_1LE0LD_0LA1LG_1RB1RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RG_1RD0LF_1RE0RD_0RA1RG_1LB1LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_2335_13 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LD0RF_1LE0LD_0LA1LG_1RB1RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RG_1RD0LF_1RE0RD_0RA1RG_1LB1LF_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2335_14 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LD0RG_1RE0LD_1RF0LA_0RE1LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.
