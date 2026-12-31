(* SBC7_10119.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10119) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_10119_00 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD0RG_0LE0RF_1LA1RE_0RB0LD_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10119_01 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD1LC_1LE1RG_1RD1LB_---0LA_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_10119_02 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD1RG_0LE0RF_1LA1RE_0RB0LD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_10119_03 : ~halts (TM_from_str "1RB1LF_1RC1RG_0LD0LC_---1LE_1LA0RF_0LE1LF_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10119_04 : ~halts (TM_from_str "1RB1LF_1RC1RG_0LD0LE_1LE0RD_0LA0RA_0LB1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_0RD0RE_1RE0LD_0RA0LA_0RB1RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=011110 d1a=011 *)
Lemma sbc7_10119_05 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD0LB_1LE0RA_0LF---_0RG0LA_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_10119_06 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD0LD_1LE1RB_0LA0RF_0LD0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_10119_07 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD1LA_0LE---_1RF0LE_0LC1LG_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100111 d1=100100 d1a=1 *)
Lemma sbc7_10119_08 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD1LB_1LE0RC_1LA0RA_0RF0LD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;1] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10119_09 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD1RA_0RE---_1LF0RB_0LG0LA_1RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10119_10 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0LD_0LA0RE_1RB1LD_0LB1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD0RD_0RA0LE_1LB1RD_0RB1RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10119_11 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0RB_0LA0RE_1LB1RD_1RA0LD_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_10119_12 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0RF_0LA0LE_1RF1LD_0RD1RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10119_13 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD1RD_0RB0LE_1LA0LF_0RE1RC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10119_14 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD0LE_1LC1RA_1LD0LC_1RD0RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD0RE_1RC1LA_1RD0RC_1LD0LF_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.
