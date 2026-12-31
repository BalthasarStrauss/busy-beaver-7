(* SBC7_13844.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13844) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13844_00 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA0RG_0LF0LA_1LC1LG_1RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA0LG_0RF0RA_1RC1RG_1LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13844_01 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA0RG_0LF0LA_1LC1LG_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA0LG_0RF0RA_1RC1RG_1LC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13844_02 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA1RG_0LF0LE_1LC0RE_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA1LG_0RF0RE_1RC0LE_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E C [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13844_03 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA1RG_0LF0LE_1LC1LC_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA1LG_0RF0RE_1RC1RC_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E C [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13844_04 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA1RG_0LF0LE_1RE1LC_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA1LG_0RF0RE_1LE1RC_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E C [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13844_05 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA1RG_0LF1RD_1LC0RE_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA1LG_0RF1LD_1RC0LE_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E C [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13844_06 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA1RG_0LF1RD_1LC1LC_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA1LG_0RF1LD_1RC1RC_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E C [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13844_07 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA1RG_0LF1RD_1RE1LC_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA1LG_0RF1LD_1LE1RC_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E C [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13844_08 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RF_0LA0LG_1LC0RF_1RB1LB_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LF_0RA0RG_1RC0LF_1LB1RB_1LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13844_09 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RF_0LA0RB_0RC0LB_1LG0LC_1RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_13844_10 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RF_0LA1LC_1LC1LB_1RB1RG_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LF_0RA1RC_1RC1RB_1LB1LG_1LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [0;1;0] [1] [1;1;1;0;0;1] [1;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_13844_11 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RF_0LA1LG_1RF1LC_1RD0RA_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LF_0RA1RG_1LF1RC_1LD0LA_0RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;0] [0] [1;1;1;0;0;0] [1;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13844_12 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RF_0LA1RG_1LC1LB_0RD1LB_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LF_0RA1LG_1RC1RB_0LD1RB_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13844_13 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RG_0LA0LF_1RC---_1LC0LG_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LG_0RA0RF_1LC---_1RC0RG_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13844_14 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RG_0LA0LF_1RC0RA_0RC0LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LG_0RA0RF_1LC0LA_0LC0RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E G [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
