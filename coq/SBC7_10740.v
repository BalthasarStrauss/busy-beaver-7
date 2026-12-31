(* SBC7_10740.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10740) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10740_00 : ~halts (TM_from_str "1RB1RB_1RC1RB_1LD0RB_0LA0LE_1LF1LC_---0LG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LB_1RD0LB_0RA0RE_1RF1RC_---0RG_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10740_01 : ~halts (TM_from_str "1RB1RB_1RC1RB_1LD0RB_0LA0LE_1LG1LF_0RC---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LB_1RD0LB_0RA0RE_1RG1RF_0LC---_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_10740_02 : ~halts (TM_from_str "1RB1RB_1RC1RB_1LD0RE_0LA0LE_1LF0RB_1LG---_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LB_1RD0LE_0RA0RE_1RF0LB_1RG---_0RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_10740_03 : ~halts (TM_from_str "1RB1RB_1RC1RB_1LD1RF_1LA0LE_0LE1LD_0RB0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_10740_04 : ~halts (TM_from_str "1RB1RB_1RC1RB_1LD1RF_1LA0LE_0LE1LD_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_10740_05 : ~halts (TM_from_str "1RB1RB_1RC1RB_1LD1RF_1LA0LE_0LE1LD_0RB0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_10740_06 : ~halts (TM_from_str "1RB1RB_1RC1RB_1LD1RF_1LA0LE_0LE1LD_0RB1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_10740_07 : ~halts (TM_from_str "1RB1RB_1RC1RB_1LD1RF_1LA0LE_1LC1LD_0RB1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=1111 *)
Lemma sbc7_10740_08 : ~halts (TM_from_str "1RB1RB_1RC1RB_1RD1RG_1RE1LF_0LF---_1LA1LC_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_10740_09 : ~halts (TM_from_str "1RB1RB_1RC1RC_0RD0RG_1LE0RB_0LF0LD_0RG0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_10740_10 : ~halts (TM_from_str "1RB1RB_1RC1RC_1RD0RG_1LE0RB_0LA0LF_1LF0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_10740_11 : ~halts (TM_from_str "1RB1RB_1RC1RC_1RD0RG_1LE0RB_1LA0LF_1LF0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10740_12 : ~halts (TM_from_str "1RB1RB_1RC1RD_0RD1RF_0RE0LD_1LF1RA_0LG---_1LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10740_13 : ~halts (TM_from_str "1RB1RB_1RC1RD_1LA---_0LE1RF_0LB1LE_0RA0RG_0LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10740_14 : ~halts (TM_from_str "1RB1RB_1RC1RD_1LA---_0LE1RF_0LB1LE_0RA0RG_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
