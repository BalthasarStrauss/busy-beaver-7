(* SBC7_6372.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6372) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=11 *)
Lemma sbc7_6372_00 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LG0LD_1RA0LE_1RB1LC_0RB---_1RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6372_01 : ~halts (TM_from_str "1RB0RF_1LC1RD_0RA0LD_1RA0LE_1LD1LC_1RG---_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6372_02 : ~halts (TM_from_str "1RB0RF_1LC1RD_0RD0LB_1RF1LE_0LD0RC_0RB1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6372_03 : ~halts (TM_from_str "1RB0RF_1LC1RD_0RD0LD_1RE0LA_0RB1LG_0LB0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_6372_04 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LC0LD_0LE0LG_1LA0RF_1RA---_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LD_1RC0RD_0RE0RG_1RA0LF_1LA---_1RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_6372_05 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LC0LD_0LE0LG_1LF0RF_1RA---_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LD_1RC0RD_0RE0RG_1RF0LF_1LA---_1RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_6372_06 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LC0RD_1RG1LE_0LF0RF_0LD0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6372_07 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LF0LD_1RA0RE_0LB---_0RG0LG_0LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6372_08 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LF0LD_1RA0RE_0LF---_0RG0LG_0LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111001 d1a=- *)
Lemma sbc7_6372_09 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LG0LD_1RE0LC_0LA0RA_1RA---_0LD1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_6372_10 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LG1LA_1RE1RD_1LC0RG_---0LB_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_6372_11 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LG1LA_1RE1RD_1LC0RG_---0LE_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6372_12 : ~halts (TM_from_str "1RB0RF_1LC1RD_1RA0RD_---0LE_1LF0LB_1LB0RG_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LD_1LA0LD_---0RE_1RF0RB_1RB0LG_1RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6372_13 : ~halts (TM_from_str "1RB0RF_1LC1RD_1RA0RD_---0LE_1LF0LB_1LB0RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LD_1LA0LD_---0RE_1RF0RB_1RB0LG_1RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6372_14 : ~halts (TM_from_str "1RB0RF_1LC1RD_1RA0RD_---0LE_1LF0LB_1LB1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LD_1LA0LD_---0RE_1RF0RB_1RB1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
