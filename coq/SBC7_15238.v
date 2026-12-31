(* SBC7_15238.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15238) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15238_00 : ~halts (TM_from_str "1RB0RG_1RC1RC_0LD---_1LF0LE_1RG1LD_1RF1RA_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15238_01 : ~halts (TM_from_str "1RB0RG_1RC1RC_0LD0LA_0RB0LE_1RF1LE_---1RG_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_15238_02 : ~halts (TM_from_str "1RB0RG_1RC1RC_0RD0LF_1RE1RA_1LC1RA_0LA1LD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15238_03 : ~halts (TM_from_str "1RB0RG_1RC1RC_0RD0RA_1RE0LD_0LF---_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_15238_04 : ~halts (TM_from_str "1RB0RG_1RC1RC_1LD0LF_1RA1RE_---1LF_1LB0LG_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LC_1RD0RF_1LA1LE_---1RF_1RB0RG_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15238_05 : ~halts (TM_from_str "1RB0RG_1RC1RC_1RD0LC_0RE1RF_1LF1RF_1LC0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15238_06 : ~halts (TM_from_str "1RB0RG_1RC1RC_1RD1RG_0LE1RF_1RA0LD_1LE---_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15238_07 : ~halts (TM_from_str "1RB0RG_1RC1RD_0LB---_0RE0RA_1LF0LE_0LG1LF_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15238_08 : ~halts (TM_from_str "1RB0RG_1RC1RD_0LD0LG_1RF1LE_1RG0LC_0RA---_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15238_09 : ~halts (TM_from_str "1RB0RG_1RC1RD_0LD0RA_1RE0LD_1LF1RC_1LD1RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15238_10 : ~halts (TM_from_str "1RB0RG_1RC1RD_0RD---_1RE0RA_0LF0LF_0LG1LF_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_15238_11 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB0RA_0RA0LE_1LG1RF_0RE---_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A D [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15238_12 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB0RA_0RC1LE_0LC0LF_0RE1LF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15238_13 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB0RA_1RE0LD_1LF1RC_1LD1RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15238_14 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB0RF_0RA0LE_1LB1LE_---1LG_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
