(* SBC7_20078.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20078) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20078_00 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LC0LD_1LA1LD_1RC1RF_0RB0RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_20078_01 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LD---_0LF0RB_1LF0RD_0RA1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LE_1RD---_0RF0LB_1RF0LD_0LA1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G C [1] [1] [0;0;1] [1] [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20078_02 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LD0LF_---1LA_0RG1RB_0RB1LC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20078_03 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LD0LF_---1LA_0RG1RB_0RG1LC_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E A [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20078_04 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LD0LF_---1LA_0RG1RB_1RC1LC_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20078_05 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LD0LF_---1LA_0RG1RB_1RC1LC_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20078_06 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LD0RB_1RB0LC_1RF0RG_0RD0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20078_07 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LD1RB_1RB0LC_1RF0RG_0RD0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20078_08 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LD1RC_1RB0LC_1RF1RG_0RD0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20078_09 : ~halts (TM_from_str "1RB1RC_0LA1RF_1LD0RE_1RE0LD_0RF1LB_0LC1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20078_10 : ~halts (TM_from_str "1RB1RC_0LA1RF_1LD0RG_1RF1LE_0RE0LC_1LC0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20078_11 : ~halts (TM_from_str "1RB1RC_0LA1RF_1RD0LD_0RE1LF_1LF1RB_0LC0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20078_12 : ~halts (TM_from_str "1RB1RC_0LA1RG_0RD0LF_1RE0RG_1LC1RC_1LA1LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20078_13 : ~halts (TM_from_str "1RB1RC_0LB0RC_0RD---_1LE1RF_0LF0RB_1RG0LG_0LA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20078_14 : ~halts (TM_from_str "1RB1RC_0LB1LC_1LD0RE_1RC1LA_---1RF_0RG0LF_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.
