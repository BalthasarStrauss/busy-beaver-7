(* SBC7_3740.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3740) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3740_00 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD0RE_1LA0LF_0RB0LE_0LG0RF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3740_01 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD0RE_1LA0LF_0RB0LE_0LG1LD_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3740_02 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD0RE_1LA0LF_0RB0LE_1LG1LD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3740_03 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD0RE_1LA0LG_0RB1RF_0LA---_1LC1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3740_04 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD0RF_1LA0LG_---0LF_0RB0LF_1LC1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3740_05 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD0RF_1LA0LG_---0LF_0RB0RA_1LC1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3740_06 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD0RF_1LA0LG_---0LF_0RB0RB_1LC1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3740_07 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD0RF_1LA0LG_---0LF_0RB1LG_1LC1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3740_08 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD0RF_1LA0LG_---0LF_0RB1RC_1LC1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3740_09 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD0RG_1LA0LF_0RB0LE_1LC1LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_3740_10 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD1RF_1RE---_0LC1LA_0RG0RD_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3740_11 : ~halts (TM_from_str "1RB0LE_1RC1RC_0LD0LF_1LE1RD_1RF1LA_1LC0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LC_0RD0RF_1RE1LD_1LF1RA_1RC0LG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3740_12 : ~halts (TM_from_str "1RB0LE_1RC1RC_0LD0RG_1RG1LA_1LF0LC_1LC0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LC_0RD0LG_1LG1RA_1RF0RC_1RC0LC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3740_13 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD0LA_1LE0RE_0LF1LG_1RC1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LC_0LD0RA_1RE0LE_0RF1RG_1LC1RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3740_14 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD0LC_1RE0RA_1LF1RA_---0LG_1LD1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.
