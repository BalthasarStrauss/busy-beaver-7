(* SBC7_11691.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11691) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11691_00 : ~halts (TM_from_str "1RB1RE_0RC1RA_1RD1RG_0LA0RF_1LD0RG_---0LE_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11691_01 : ~halts (TM_from_str "1RB1RE_0RC1RB_0LD---_0LE0RG_1RF1LD_0RA0LD_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_11691_02 : ~halts (TM_from_str "1RB1RE_0RC1RB_0LD1LF_1LA1LC_1RG0LD_0RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_11691_03 : ~halts (TM_from_str "1RB1RE_0RC1RB_0LD1RE_1LA0LE_0RG0RF_0LE---_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_11691_04 : ~halts (TM_from_str "1RB1RE_0RC1RB_0LD1RE_1LA0LE_0RG0RF_1LC---_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_11691_05 : ~halts (TM_from_str "1RB1RE_0RC1RB_0LD1RE_1LA1LC_1RF0LD_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_11691_06 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD0RG_1RA---_1LA0LF_0LC1LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_11691_07 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD0RG_1RA---_1LA0LF_1LC1LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_11691_08 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD0RG_1RA1LE_0LD0LF_0LC1LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_11691_09 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD0RG_1RA1LE_0LD0LF_0LC1RE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_11691_10 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD0RG_1RA1LE_0LD0LF_1LC1LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_11691_11 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD0RG_1RA1LE_0LD0LF_1LC1RE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_11691_12 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD0RG_1RD1RE_1LA0LF_1LC1LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11691_13 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1LF_1LA0RA_---1LC_0LD0LG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1RF_1RA0LA_---1RC_0RD0RG_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11691_14 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1LF_1LA0RA_---1LC_0LD0LG_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1RF_1RA0LA_---1RC_0RD0RG_0LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
