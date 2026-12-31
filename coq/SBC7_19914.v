(* SBC7_19914.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19914) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19914_00 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LD0LC_1LE1LF_0RD---_0LG0LB_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_0RD0RC_1RE1RF_0LD---_0RG0RB_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19914_01 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LD0LC_1LE1LF_0RD---_0LG0LB_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_0RD0RC_1RE1RF_0LD---_0RG0RB_0LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19914_02 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LG0RD_0RB1RE_0LA---_0LG0RC_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19914_03 : ~halts (TM_from_str "1RB1LF_1LC1RG_0RA0RD_0RB1RE_0LA---_0LG0RC_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19914_04 : ~halts (TM_from_str "1RB1LF_1LC1RG_0RA1LD_0RE0RE_1RA0LB_0LE0RB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19914_05 : ~halts (TM_from_str "1RB1LF_1LC1RG_1LD0LC_0LE1LF_1RF---_0LG0LB_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_1RD0RC_0RE1RF_1LF---_0RG0RB_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19914_06 : ~halts (TM_from_str "1RB1LF_1LC1RG_1LD0LC_1LE1LF_0RA---_0LG0LB_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_1RD0RC_1RE1RF_0LA---_0RG0RB_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19914_07 : ~halts (TM_from_str "1RB1LF_1LC1RG_1LD0LC_1LE1LF_0RD---_0LG0LB_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_1RD0RC_1RE1RF_0LD---_0RG0RB_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19914_08 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RA0LD_1LE1RG_0RA1LG_0LC---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_1LA0RD_1RE1LG_0LA1RG_0RC---_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19914_09 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RE0LD_0RE1LB_1RA0RF_0RF1RC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19914_10 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RE0LD_0RE1LB_1RA0RF_1LD1RC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19914_11 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RE0RD_---1LE_1LF0RA_0LB1LG_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G A [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19914_12 : ~halts (TM_from_str "1RB1LF_1RC---_0LD0LD_0LA1RE_0RF0LC_1LD0RG_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0RD0RD_0RA1LE_0LF0RC_1RD0LG_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19914_13 : ~halts (TM_from_str "1RB1LF_1RC---_0LD0LD_0LA1RE_0RF0LC_1LD0RG_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0RD0RD_0RA1LE_0LF0RC_1RD0LG_1RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19914_14 : ~halts (TM_from_str "1RB1LF_1RC---_0LD0RF_0LA0RE_1LB0LC_1LD0RG_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0RD0LF_0RA0LE_1RB0RC_1RD0LG_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
