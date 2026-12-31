(* SBC7_12801.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12801) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_12801_00 : ~halts (TM_from_str "1RB---_1RC0RC_0LD0LE_1RF0LE_1LC0RF_1RG1RC_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C A [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12801_01 : ~halts (TM_from_str "1RB---_1RC0RC_0RD1RC_1LD1LE_1LB0LF_1LE1LG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_0LD1LC_1RD1RE_1RB0RF_1RE1RG_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_12801_02 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0LG_0LF0LE_1LC0RD_1RA0RE_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0RG_0RF0RE_1RC0LD_1LA0LE_1RF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12801_03 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1LG_1LF1LE_0LC0LD_0RB0LA_1RG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1RD1RG_1RF1RE_0RC0RD_0LB0RA_1LG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12801_04 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1LE_0LG0LE_1LD1RF_1LD1RG_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12801_05 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_0LG0LE_0LF1RC_0RC1RC_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D G [0] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12801_06 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_0LG0LE_1LD1LF_0RF0LG_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12801_07 : ~halts (TM_from_str "1RB---_1RC0RD_1RD0LD_0RE0LF_1LF1RG_0LC1LA_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_12801_08 : ~halts (TM_from_str "1RB---_1RC0RD_1RD1LD_0RE0LG_1LF0RA_0LC---_0LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [1] [0] [0;1] [0] [1;0;0;0] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12801_09 : ~halts (TM_from_str "1RB---_1RC0RD_1RD1RG_0LD1LE_1LB0LF_0LD1LA_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12801_10 : ~halts (TM_from_str "1RB---_1RC0RE_0LD1RG_1LE1RD_0LG0LF_0RC1RC_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12801_11 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RG_1RC0LE_1LF1RC_1RF1RD_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12801_12 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1LB_1RE0LG_1LC0RA_0RE1LC_1LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12801_13 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RE_1LB0LD_1RB0LC_0RG0RC_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12801_14 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_0LB0LE_1LF0RD_0LG0LE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
