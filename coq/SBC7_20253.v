(* SBC7_20253.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20253) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20253_00 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1LA_1RE0LE_0RG0RF_0LG0RE_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20253_01 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RA_0LA1LD_0LD1RF_0RA0RG_1LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20253_02 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RA_0LA1LD_0LD1RF_0RA0RG_1LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20253_03 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RA_0LA1LD_0LD1RF_0RA0RG_1LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20253_04 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RA_0LA1LD_0LD1RF_0RA0RG_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_20253_05 : ~halts (TM_from_str "1RB1RE_1RC---_0RD0RB_1LE0RA_0LF0RC_1RB0LG_1LE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_20253_06 : ~halts (TM_from_str "1RB1RE_1RC---_0RD0RB_1LE0RA_0LF0RC_1RB0LG_1LE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_20253_07 : ~halts (TM_from_str "1RB1RE_1RC---_0RD0RC_1LE1RG_0LF0RA_0LA1LE_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20253_08 : ~halts (TM_from_str "1RB1RE_1RC---_0RD0RG_0RE0LE_1LF---_0LE0LA_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20253_09 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0LD_1LE1LC_1LF0RA_0LG1RF_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1RD0RD_1RE1RC_1RF0LA_0RG1LF_1LD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20253_10 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0LG_0LB0RA_1LF0RG_0RD1LB_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1RD0RG_0RB0LA_1RF0LG_0LD1RB_0RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20253_11 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0LG_0LB0RA_1LF0RG_1RC1LB_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1RD0RG_0RB0LA_1RF0LG_1LC1RB_0RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20253_12 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0LG_0LB0RA_1LF0RG_1RC1LF_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1RD0RG_0RB0LA_1RF0LG_1LC1RF_0RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20253_13 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RE_0RB0LE_0RG0LF_1RD0LA_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20253_14 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RE_1RA0LE_0RG0LF_1LD1RC_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.
