(* SBC7_14009.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14009) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14009_00 : ~halts (TM_from_str "1RB0LE_1LC---_0LF1RD_0RA0RE_1RC0RC_0LG1LF_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14009_01 : ~halts (TM_from_str "1RB0LE_1LC---_0LF1RD_0RA0RE_1RC0RG_0LG1LF_1RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14009_02 : ~halts (TM_from_str "1RB0LE_1LC---_0LG1RD_0RE1LA_1LF0RC_0LG0LD_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_0RG1LD_0LE1RA_1RF0LC_0RG0RD_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14009_03 : ~halts (TM_from_str "1RB0LE_1LC---_0RA0RD_1RF0LB_1LF---_1RC0RG_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14009_04 : ~halts (TM_from_str "1RB0LE_1LC---_0RA0RD_1RF0LB_1LF0RD_1RC0RG_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14009_05 : ~halts (TM_from_str "1RB0LE_1LC---_0RA1RD_1RF0RB_0RD1LC_1LG1RE_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14009_06 : ~halts (TM_from_str "1RB0LE_1LC---_0RE0LD_1RE0RB_0RF0LG_0LA1RD_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14009_07 : ~halts (TM_from_str "1RB0LE_1LC---_0RG0LD_1RE0LA_0RF---_0LA1RC_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14009_08 : ~halts (TM_from_str "1RB0LE_1LC---_0RG0LD_1RE0LA_0RF---_1LG1RC_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14009_09 : ~halts (TM_from_str "1RB0LE_1LC---_0RG0LD_1RE0LA_0RF0LB_1LF1RC_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14009_10 : ~halts (TM_from_str "1RB0LE_1LC---_1LD1RD_1RF0LA_1LB0RE_0RG0LC_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14009_11 : ~halts (TM_from_str "1RB0LE_1LC---_1LD1RD_1RF0LA_1LB0RE_0RG1RF_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14009_12 : ~halts (TM_from_str "1RB0LE_1LC---_1LF1RD_0RF0LA_0RC1RB_0LG0RE_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14009_13 : ~halts (TM_from_str "1RB0LE_1LC---_1RA0LD_1LC0LF_1RC1RF_0RG1RB_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14009_14 : ~halts (TM_from_str "1RB0LE_1LC---_1RA0LD_1LC0LF_1RC1RF_0RG1RD_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
