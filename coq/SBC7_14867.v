(* SBC7_14867.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14867) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_14867_00 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RB_0LA0LB_1LF---_0LC0RG_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD1LB_0RA0RB_1RF---_0RC0LG_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C D [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14867_01 : ~halts (TM_from_str "1RB0RE_0RC0RF_1RD---_1LA0RE_0RF0LF_1LD1RG_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14867_02 : ~halts (TM_from_str "1RB0RE_0RC0RF_1RD0LB_0RE1RB_0LF0RB_1LG---_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14867_03 : ~halts (TM_from_str "1RB0RE_0RC0RF_1RD0LE_1LC0RG_0RF1RB_0LD0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14867_04 : ~halts (TM_from_str "1RB0RE_0RC0RF_1RD0LE_1LC0RG_0RF1RB_0LD1RF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14867_05 : ~halts (TM_from_str "1RB0RE_0RC0RF_1RD1LE_0LC---_0LF1LF_1RA1RG_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14867_06 : ~halts (TM_from_str "1RB0RE_0RC0RF_1RD1LE_0LC---_0LF1LF_1RA1RG_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14867_07 : ~halts (TM_from_str "1RB0RE_0RC0RF_1RD1RA_0RE0LF_1LC---_0RC1LG_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14867_08 : ~halts (TM_from_str "1RB0RE_0RC0RG_0LD0LE_1LA0LB_1LD1LF_1LC---_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LG_0RD0RE_1RA0RB_1RD1RF_1RC---_1LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14867_09 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD0RD_0LA0LG_0LF---_1LC0LD_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD0LD_0RA0RG_0RF---_1RC0RD_0LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14867_10 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD0RF_1LA0LD_0RB0LE_0LC---_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14867_11 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD0RF_1LA0LD_0RB0RC_0LC---_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14867_12 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD0RF_1RA0RF_1LC1RB_0RE0LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14867_13 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1LD_1LA0LD_0RB1LF_0LD---_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14867_14 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RA_0LA0RC_1LF0RD_0LB0LF_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.
