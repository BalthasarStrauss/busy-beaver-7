(* SBC7_11796.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11796) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_11796_00 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LF1RD_1LC0RE_1LC0RA_1RA0LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_11796_01 : ~halts (TM_from_str "1RB1RE_1LC1RG_0RA0LD_0LE1LA_1RF1LC_1RC1RC_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11796_02 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LD0LC_1RE1LG_0LC0RF_1RA---_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_1RD0RC_1LE1RG_0RC0LF_1LA---_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_11796_03 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LE0RD_---1LB_0LF0LB_1LG0RF_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_1RE0LD_---1RB_0RF0RB_1RG0LF_0LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_11796_04 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LE1LD_0LC---_1LF0LA_1RE0RB_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_1RE1RD_0RC---_1RF0RA_1LE0LB_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11796_05 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LF0LD_0LE---_1LC0RD_1RB1LF_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11796_06 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LF0LD_0LE---_1RD1LC_1RB1LF_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11796_07 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LF1RD_1LA1LE_1LB0RC_0LD---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_1RF1LD_1RA1RE_1RB0LC_0RD---_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11796_08 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RA0LD_0RB1LC_1RB1LF_---0LC_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=111101 d1=111111 d1a=11111 *)
Lemma sbc7_11796_09 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RB1LD_1LE1LE_1RF0LB_1RA1RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11796_10 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RD1LB_---0RA_0RG0RF_1LC0RD_0LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11796_11 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RD1LB_0RA0RA_1RC0RF_0LA0RD_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11796_12 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RD1LB_0RA0RA_1RC0RF_0LE0RD_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11796_13 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RD1LB_0RB0RA_1RD0RF_0LD0RD_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11796_14 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RD1LB_0RB0RA_1RD0RF_1LC0RD_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.
