(* SBC7_14057.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14057) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14057_00 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RA1RD_0RF1RE_1LA0LD_1RC0RF_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_14057_01 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0LG_1RG1LE_1LC0RF_0LD1RG_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0RD0RG_1LG1RE_1RC0LF_0RD1LG_0LE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F E G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_14057_02 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RB_0LA0RE_0RF0LG_1LC1RA_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F C [0] [0] [1;0;0] [0] [0;0;1;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14057_03 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RF_0LF0RE_1LC1LC_1RA1RG_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14057_04 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RF_0RA1LD_0LF0LA_1RA0RG_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_14057_05 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RF_1RF1LA_0RC1LC_1RG0LB_1LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=010010 d1a=01 *)
Lemma sbc7_14057_06 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RG_0LA0RE_0RF1LC_1LC1RA_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F C [0] [0] [1;0;0] [0] [0;1;1;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_14057_07 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RG_0LA0RE_0RF1LC_1LC1RA_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F C [0] [0] [1;0;0] [0] [0;0;1;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_14057_08 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RG_0LA0RE_0RF1LC_1LC1RA_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F C [0] [0] [1;0;0] [0] [0;0;1;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_14057_09 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RG_0LA0RE_0RF1LC_1LC1RA_1RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;1;1;1;0;0] [1;1;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_14057_10 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RG_0LA0RE_0RF1LC_1LC1RA_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F C [0] [0] [1;0;0] [0] [0;0;1;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_14057_11 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RG_0LA0RE_0RF1LC_1LC1RA_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F C [0] [0] [1;0;0] [0] [0;0;1;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_14057_12 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RG_0LA0RE_0RF1LC_1LG1RA_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F C [0] [0] [1;0;0] [0] [0;0;1;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_14057_13 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RG_0LA0RE_0RF1LC_1LG1RA_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F C [0] [0] [1;0;0] [0] [0;0;1;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14057_14 : ~halts (TM_from_str "1RB0LE_1RC---_0LD1LF_1LA0RC_1RF0RC_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
