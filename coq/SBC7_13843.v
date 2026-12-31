(* SBC7_13843.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13843) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13843_00 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1LF_1LD0LE_1RF0RC_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13843_01 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1LF_1RC1LA_1RF0RC_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13843_02 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1RA_1RE1LF_0RF0LC_1LC0RG_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_0RD1LA_1LE1RF_0LF0RC_1RC0LG_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13843_03 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0LD_1RE0LA_1LF0RC_1LC0LG_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_0LD0RD_1LE0RA_1RF0LC_1RC0RG_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13843_04 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0RB_0LE1RA_1RF0LC_1LF0LG_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13843_05 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0RB_0LE1RA_1RF1RG_1LF0LG_0LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_13843_06 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0RB_1RE1RA_0LF1LG_1RB1LG_0LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A B [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_13843_07 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0RB_1RE1RF_0LF1LG_1RB1LG_0LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F B [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13843_08 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0RE_1LE1LB_0LF1RG_1RC1LD_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_0LD0LE_1RE1RB_0RF1LG_1LC1RD_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_13843_09 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0RF_1LD1RA_1LG1LF_0RG0LF_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_0LD0LF_1RD1LA_1RG1RF_0LG0RF_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=100101 d1=111101 d1a=11 *)
Lemma sbc7_13843_10 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0RG_1RE1LG_1LF1LG_0LC0LD_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_0LD0LG_1LE1RG_1RF1RG_0RC0RD_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G D E [0] [0] [0;1] [0] [1;0;0;1;0;1] [1;1;1;1;0;1] [0;1;0;1;0;1] [1;1] [0;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=100101 d1=111101 d1a=11 *)
Lemma sbc7_13843_11 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0RG_1RE1LG_1LF1LG_0RD0LD_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_0LD0LG_1LE1RG_1RF1RG_0LD0RD_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G D E [0] [0] [0;1] [0] [1;0;0;1;0;1] [1;1;1;1;0;1] [0;1;0;1;0;1] [1;1] [0;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=100101 d1=111101 d1a=11 *)
Lemma sbc7_13843_12 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0RG_1RE1LG_1LF1LG_1RD0LD_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_0LD0LG_1LE1RG_1RF1RG_1LD0RD_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G D E [0] [0] [0;1] [0] [1;0;0;1;0;1] [1;1;1;1;0;1] [0;1;0;1;0;1] [1;1] [0;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=100101 d1=111101 d1a=11 *)
Lemma sbc7_13843_13 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0RG_1RE1LG_1LF1LG_1RE0LD_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_0LD0LG_1LE1RG_1RF1RG_1LE0RD_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G D E [0] [0] [0;1] [0] [1;0;0;1;0;1] [1;1;1;1;0;1] [0;1;0;1;0;1] [1;1] [0;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_13843_14 : ~halts (TM_from_str "1RB0LE_0RC---_1LB1RD_1RE0LG_1RF1RG_0LE0RB_1LD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [0;1;0] [0] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;0;0;1;0] [1;1] [1;1;0;1] 15000%N. Qed.
