(* SBC7_17327.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17327) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_17327_00 : ~halts (TM_from_str "1RB1RG_1RC0LA_1RD0LF_1LE1LB_0RA0LF_1RG0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A E [0] [0] [0] [0] [0;1;0] [0;1;1] [0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17327_01 : ~halts (TM_from_str "1RB1RG_1RC0LA_1RD0RF_1LE0RB_1LC0LE_0RA0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17327_02 : ~halts (TM_from_str "1RB1RG_1RC0LA_1RD1LB_1LE0RE_0RA0LF_0LD0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A E [0] [0] [0] [0] [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17327_03 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD---_0LE1LD_1RF1RG_1RA0RE_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17327_04 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD0RE_0LA1LD_---1LF_1RG0RA_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17327_05 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD1RC_0LE0RC_1LF0RE_1LG---_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RB_0RD1LC_0RE0LC_1RF0LE_1RG---_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17327_06 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD1RE_0LA1LD_---0RF_1RG0RA_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17327_07 : ~halts (TM_from_str "1RB1RG_1RC0LB_0LD1RE_0LA1LD_---0RF_1RG0RA_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17327_08 : ~halts (TM_from_str "1RB1RG_1RC0LB_1RD---_0LE1LD_1RF1LB_1RA0RA_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17327_09 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD0RA_1LE1RD_1RG1LF_---0RB_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17327_10 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD0RA_1LE1RD_1RG1LF_---0RB_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17327_11 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD0RA_1LE1RD_1RG1LF_---0RB_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17327_12 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD0RA_1LF0RE_1LE0RB_1RF1RA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17327_13 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD0LC_1LE1RF_0LB0RC_0RA0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17327_14 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD0LC_1LE1RF_0LB0RC_0RA0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.
