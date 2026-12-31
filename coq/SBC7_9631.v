(* SBC7_9631.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9631) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_9631_00 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD1RC_1LE0RB_0LG0LB_1RF0LA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_9631_01 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD1RC_1LE0RB_1LG0LB_1RF0LA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9631_02 : ~halts (TM_from_str "1RB1LE_1RC1LG_0LD0RE_1RE1LA_0RF---_1LC1RG_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_9631_03 : ~halts (TM_from_str "1RB1LE_1RC1LG_0LD0RF_1LB0LE_0LD0RE_0RG---_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RG_0RD0LF_1RB0RE_0RD0LE_0LG---_1RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_9631_04 : ~halts (TM_from_str "1RB1LE_1RC1LG_0LD0RF_1LB0LE_0LD0RE_0RG---_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RG_0RD0LF_1RB0RE_0RD0LE_0LG---_1RE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9631_05 : ~halts (TM_from_str "1RB1LE_1RC1LG_0RD---_0RE0RC_1RF1RB_0LB0LB_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9631_06 : ~halts (TM_from_str "1RB1LE_1RC1LG_0RD---_0RE0RC_1RF1RB_0LB0RG_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9631_07 : ~halts (TM_from_str "1RB1LE_1RC1LG_0RD0LE_1LE1LB_0LF0RB_1RC1LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RG_0LD0RE_1RE1RB_0RF0LB_1LC1RA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9631_08 : ~halts (TM_from_str "1RB1LE_1RC1LG_0RD0LE_1LE1LF_0LF0RB_1RC1LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RG_0LD0RE_1RE1RF_0RF0LB_1LC1RA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9631_09 : ~halts (TM_from_str "1RB1LE_1RC1LG_0RD0LE_1LE1RC_0LF0RB_1RC1LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RG_0LD0RE_1RE1LC_0RF0LB_1LC1RA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9631_10 : ~halts (TM_from_str "1RB1LE_1RC1LG_0RD1LA_1LE1RA_0LF0RB_0LA0RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_9631_11 : ~halts (TM_from_str "1RB1LE_1RC1LG_0RD1RC_1LE0RB_0LF---_0RB1LG_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_9631_12 : ~halts (TM_from_str "1RB1LE_1RC1LG_0RD1RF_1RE0LA_1LD0RB_0LA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_9631_13 : ~halts (TM_from_str "1RB1LE_1RC1LG_1LD0LG_1RF0LA_0RE0LC_0RA0RB_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9631_14 : ~halts (TM_from_str "1RB1LE_1RC1LG_1LD0RA_1LF0LE_0LG0LD_1RB0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RG_1RD0LA_1RF0RE_0RG0RD_1LB0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
