(* SBC7_17353.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17353) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_17353_00 : ~halts (TM_from_str "1RB1RG_1RC1RC_0LD---_1LF0LE_1LG1LD_1RA1RF_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17353_01 : ~halts (TM_from_str "1RB1RG_1RC1RC_0LD---_1RA0RE_0LE1LF_1LD0LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17353_02 : ~halts (TM_from_str "1RB1RG_1RC1RC_0LD---_1RF0LE_1LG1LD_1RA0RC_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17353_03 : ~halts (TM_from_str "1RB1RG_1RC1RC_1LD---_1LF0RE_0RA0LC_1RF0RA_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111011 d1=101011 d1a=1 *)
Lemma sbc7_17353_04 : ~halts (TM_from_str "1RB1RG_1RC1RC_1LD0RF_1RB1LE_1LF0LF_1RA0LC_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [1;1;0] [1] [1;1;1;0;1;1] [1;0;1;0;1;1] [1;1;0;1;1;0] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17353_05 : ~halts (TM_from_str "1RB1RG_1RC1RD_0LB---_0LE1LE_1LF0LD_1RA0RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17353_06 : ~halts (TM_from_str "1RB1RG_1RC1RD_0LD0RA_1LF0LE_1LB0RC_0RB1LE_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_17353_07 : ~halts (TM_from_str "1RB1RG_1RC1RD_0LD0RF_0LE1LD_1RF1LE_0RA0LF_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17353_08 : ~halts (TM_from_str "1RB1RG_1RC1RD_0RD---_0LE0RA_1LF0RC_1RD0LG_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17353_09 : ~halts (TM_from_str "1RB1RG_1RC1RD_0RD0LD_1LE1RF_0LB0RC_0RA0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17353_10 : ~halts (TM_from_str "1RB1RG_1RC1RD_0RD0LD_1LE1RF_0LB0RC_0RA1RE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17353_11 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB0RA_0RC1LE_0RE0LF_1LB1LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17353_12 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD---_1RF1RE_0LA0LF_1LA0RD_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17353_13 : ~halts (TM_from_str "1RB1RG_1RC1RD_1RD0RB_0RE0RC_1RF0LF_0LA1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17353_14 : ~halts (TM_from_str "1RB1RG_1RC1RE_0LD---_1LF0LE_0LD1LD_1RA0RE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
