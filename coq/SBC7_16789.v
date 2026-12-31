(* SBC7_16789.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16789) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16789_00 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RB0LD_1LA1RB_1RF0RG_0RC0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16789_01 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RB0LD_1LA1RB_1RF1RG_0RC0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16789_02 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RD0LD_1LA1RB_1RF0RG_0RC0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16789_03 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RD0LD_1LA1RB_1RF1RG_0RC0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16789_04 : ~halts (TM_from_str "1RB1RC_1LC1RF_0LD0LC_1LE1LG_1RB---_0RA0RG_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LF_0RD0RC_1RE1RG_1LB---_0LA0LG_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_16789_05 : ~halts (TM_from_str "1RB1RC_1LC1RF_0LD0RA_1RE0LE_0RB0LC_0RG---_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16789_06 : ~halts (TM_from_str "1RB1RC_1LC1RF_0LE0RD_0RB1LC_1RD0LA_0RC1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16789_07 : ~halts (TM_from_str "1RB1RC_1LC1RF_0LE1RD_0RB0LC_1RB0LD_0RG---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16789_08 : ~halts (TM_from_str "1RB1RC_1LC1RF_0LF0RD_---0RE_0LB0RG_1RG0LA_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16789_09 : ~halts (TM_from_str "1RB1RC_1LC1RF_0LF0RD_0RB0LE_0RB0RG_1RD0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16789_10 : ~halts (TM_from_str "1RB1RC_1LC1RF_0LF0RD_0RE0LE_0RB---_1RG0LA_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16789_11 : ~halts (TM_from_str "1RB1RC_1LC1RF_0LF0RD_0RG0LE_0RB0LC_1RE0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16789_12 : ~halts (TM_from_str "1RB1RC_1LC1RF_0LG0RD_0RB1RE_1LB---_0RC0LA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16789_13 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LA0LD_1RE0LA_0RB---_0RG1RD_1LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_16789_14 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RB0LD_1LE0LF_1LB1LD_1RA0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LF_1LB0RD_1RE0RF_1RB1RD_1LA0RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F D [1] [0] [1] [0] [1;1;0;1] [0;1;0;1] [1;1;1;1] [0;1] [1;1;0;1] 15000%N. Qed.
