(* SBC7_3733.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3733) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=00 d1=10 d1a=11 *)
Lemma sbc7_3733_00 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RE_1RE0RG_1LF0RC_1LB0LA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;0] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=00 d1=10 d1a=11 *)
Lemma sbc7_3733_01 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RE_1RE0RG_1LF0RC_1LB0LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;0] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=00 d1=10 d1a=11 *)
Lemma sbc7_3733_02 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RE_1RE1RG_1LF0RC_1LB0LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;0] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=00 d1=10 d1a=11 *)
Lemma sbc7_3733_03 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RE_1RE1RG_1LF0RC_1LB0LA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;0] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3733_04 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RG_1LA0RB_1LA0LD_0RA1RD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3733_05 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RG_1LA0RB_1LA0LD_0RE1RD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3733_06 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RG_1LA0RB_1LA0LE_0RA1RD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3733_07 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RG_1LA0RB_1LA0LE_0RE1RD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3733_08 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD1RE_1LA0RC_1LA0RD_0LG1LF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3733_09 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD1RE_1LE0RE_0RA0LB_0LD1LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_3733_10 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD1RG_1LA0RB_0LF1LA_1RA1RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_3733_11 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD1RG_1LA0RB_0LF1LA_1RB1RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3733_12 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD1RG_1LE0RG_0RA0LB_0LD1RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3733_13 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD1RG_1LE0RG_0RA1LF_0LD1RA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_3733_14 : ~halts (TM_from_str "1RB0LE_1RC1LG_0LD0RF_1LB0RE_0RC---_1LD1RC_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RG_0RD0LF_1RB0LE_0LC---_1RD1LC_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.
