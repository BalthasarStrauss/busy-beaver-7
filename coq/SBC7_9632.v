(* SBC7_9632.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9632) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9632_00 : ~halts (TM_from_str "1RB1LE_1RC1LG_1LD0RF_0LB1LA_1LB---_0RD1RC_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RG_1RD0LF_0RB1RA_1RB---_0LD1LC_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9632_01 : ~halts (TM_from_str "1RB1LE_1RC1LG_1LD0RF_1LB0LE_0LD0RE_0RG---_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RG_1RD0LF_1RB0RE_0RD0LE_0LG---_1RE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_9632_02 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD1RF_1RE1RC_1LD0RB_1RG0LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9632_03 : ~halts (TM_from_str "1RB1LE_1RC1RA_0RD1RC_1LD1LE_0LG0LF_1LB0LA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LA_0LD1LC_1RD1RE_0RG0RF_1RB0RA_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9632_04 : ~halts (TM_from_str "1RB1LE_1RC1RA_0RD1RC_1LD1LE_1LG0LF_1LB0LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LA_0LD1LC_1RD1RE_1RG0RF_1RB0RA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=1 *)
Lemma sbc7_9632_05 : ~halts (TM_from_str "1RB1LE_1RC1RA_1LD0RF_0RG0LA_0LB0RG_1RE1RE_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=1 *)
Lemma sbc7_9632_06 : ~halts (TM_from_str "1RB1LE_1RC1RA_1LD0RF_1LF0LA_0LB0RG_1RE1RE_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=1 *)
Lemma sbc7_9632_07 : ~halts (TM_from_str "1RB1LE_1RC1RA_1LD0RF_1RA0LA_0LB0RG_1RE1RE_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9632_08 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD---_1LB1RE_0RG0LF_0LA1LB_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9632_09 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD---_1LB1RE_0RG0LF_0LA1LE_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9632_10 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD---_1LE1RE_0RG0LF_0LA1LB_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_9632_11 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0RG_1LB1RE_0RC0LF_0LA1LE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_9632_12 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0RG_1LB1RE_0RC0LF_0LA1LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111101 d1=011101 d1a=0111 *)
Lemma sbc7_9632_13 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD1RF_0LA0RA_0LG0RC_1LG---_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [0;1;1;1;0;1] [0;0;1;0;0;1] [0;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111110 d1=101110 d1a=10111 *)
Lemma sbc7_9632_14 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD1RG_0RE0RA_0LF0RC_0LA0LD_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1;0;1;1;1] [1;1;0] 15000%N. Qed.
