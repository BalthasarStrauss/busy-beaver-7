(* SBC7_10708.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10708) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10708_00 : ~halts (TM_from_str "1RB1RB_1RC0LD_1LB0RE_1LB0LD_1RF1RB_0LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10708_01 : ~halts (TM_from_str "1RB1RB_1RC0LD_1LB0RE_1LF0RB_1LA1RE_1LB1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RD_1RB0LE_1RF0LB_1RA1LE_1RB1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_10708_02 : ~halts (TM_from_str "1RB1RB_1RC0LD_1LB0RE_1LF0RC_1RA1RC_---0LG_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_10708_03 : ~halts (TM_from_str "1RB1RB_1RC0LD_1LB0RE_1LF0RC_1RA1RC_---0LG_1LB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10708_04 : ~halts (TM_from_str "1RB1RB_1RC0LD_1LB0RF_---1LE_1LF0LG_0LA0RG_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RD_1RB0LF_---1RE_1RF0RG_0RA0LG_0LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10708_05 : ~halts (TM_from_str "1RB1RB_1RC0LD_1LB0RF_---1LE_1LF0LG_0LA1RG_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RD_1RB0LF_---1RE_1RF0RG_0RA1LG_0LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10708_06 : ~halts (TM_from_str "1RB1RB_1RC0LD_1LB0RF_0LE0LD_0RC1RC_1RG---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_10708_07 : ~halts (TM_from_str "1RB1RB_1RC0LD_1LB0RF_1LG0RE_1LB1RC_1RA1RC_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_10708_08 : ~halts (TM_from_str "1RB1RB_1RC0LD_1LB0RF_1LG0RE_1LB1RE_1RA1RC_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10708_09 : ~halts (TM_from_str "1RB1RB_1RC0LD_1LB1RE_1LB0LD_1LF---_1RA0RG_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101 d1=111 d1a=11 *)
Lemma sbc7_10708_10 : ~halts (TM_from_str "1RB1RB_1RC0LD_1LD1RC_0RG1LE_0LF1LB_1RD1LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RD_1RD1LC_0LG1RE_0RF1RB_1LD1RA_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1] [1;1;1] [1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_10708_11 : ~halts (TM_from_str "1RB1RB_1RC0LD_1RD0RC_1RE1LG_0RF---_1LA0RA_1LC0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_10708_12 : ~halts (TM_from_str "1RB1RB_1RC0LD_1RD0RG_1LE0RB_0LA0LF_1LB0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_10708_13 : ~halts (TM_from_str "1RB1RB_1RC0LD_1RD0RG_1LE0RB_0LA0LF_1LF0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_10708_14 : ~halts (TM_from_str "1RB1RB_1RC0LD_1RD0RG_1LE0RB_1RC0LF_1LB0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
