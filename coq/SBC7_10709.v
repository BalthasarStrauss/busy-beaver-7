(* SBC7_10709.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10709) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_10709_00 : ~halts (TM_from_str "1RB1RB_1RC0LD_1RD0RG_1LE0RB_1RC0LF_1LF0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10709_01 : ~halts (TM_from_str "1RB1RB_1RC0LD_1RD1LG_0RE0LB_1LF1RA_1LA0RC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_10709_02 : ~halts (TM_from_str "1RB1RB_1RC0LD_1RD1RG_1LE0RB_0LF0LB_1RB1LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_10709_03 : ~halts (TM_from_str "1RB1RB_1RC0LE_0LD0RF_1LB1RD_1LG0RD_1RA1RC_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_10709_04 : ~halts (TM_from_str "1RB1RB_1RC0LE_0RD1LG_1LD0RA_0LB1LF_1LE1LC_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RE_0LD1RG_1RD0LA_0RB1RF_1RE1RC_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10709_05 : ~halts (TM_from_str "1RB1RB_1RC0LE_1LD0RE_---1LA_1RC1LF_0LA0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RE_1RD0LE_---1RA_1LC1RF_0RA0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10709_06 : ~halts (TM_from_str "1RB1RB_1RC0LE_1LD0RE_---1LA_1RC1LF_0LA0LG_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RE_1RD0LE_---1RA_1LC1RF_0RA0RG_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10709_07 : ~halts (TM_from_str "1RB1RB_1RC0LE_1LD0RF_0RC0LB_1LB0LE_1RG---_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10709_08 : ~halts (TM_from_str "1RB1RB_1RC0LE_1LD0RF_0RC0LE_1LB0LE_1RG---_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10709_09 : ~halts (TM_from_str "1RB1RB_1RC0LE_1LD0RF_0RC1LA_1LB0LE_1RG---_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_10709_10 : ~halts (TM_from_str "1RB1RB_1RC0LE_1RD0RA_0LE0RE_1LF1LE_0LA0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RE_1LD0LA_0RE0LE_1RF1RE_0RA0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_10709_11 : ~halts (TM_from_str "1RB1RB_1RC0LE_1RD0RA_0LE1LF_1LF1LE_0LA0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RE_1LD0LA_0RE1RF_1RF1RE_0RA0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_10709_12 : ~halts (TM_from_str "1RB1RB_1RC0LE_1RD0RA_1LA1LF_1LF1LE_0LA0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RE_1LD0LA_1RA1RF_1RF1RE_0RA0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_10709_13 : ~halts (TM_from_str "1RB1RB_1RC0LE_1RD0RC_0RE0RA_1LF1LG_1LB---_0RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10709_14 : ~halts (TM_from_str "1RB1RB_1RC0LE_1RD1LC_1LA1RF_---1LB_1RG0RG_1RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
