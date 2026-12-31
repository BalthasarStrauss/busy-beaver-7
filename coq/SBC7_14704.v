(* SBC7_14704.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14704) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14704_00 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LE_1LE1RG_0LB0LC_1LB---_0RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14704_01 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LE_1LE1RG_0LB0LC_1LB---_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14704_02 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LE_1LE1RG_0LB0LC_1LB---_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14704_03 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LE_1LE1RG_0LB0LC_1LB---_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14704_04 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LE_1LE1RG_0LB0LC_1LB---_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14704_05 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LE_1LE1RG_0LB0LC_1LB---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14704_06 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LG_1LE1RG_0LB1RC_0LD---_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14704_07 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD1LE_1LE1RB_0LB0RA_0LG---_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_14704_08 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD0RD_0LE0RA_1LF0LG_1LB0LA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;1;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;1;0;1;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14704_09 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD0RG_0LA0LE_0RC0LF_0LB---_1RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14704_10 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD0RG_0LA0LE_1RD0LF_0LB---_1RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14704_11 : ~halts (TM_from_str "1RB0RC_1RC0RF_1RD1LE_1LA0LE_0LB0RA_0LG---_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14704_12 : ~halts (TM_from_str "1RB0RC_1RC0RF_1RD1LE_1LA0LE_0LB0RA_0LG---_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14704_13 : ~halts (TM_from_str "1RB0RC_1RC0RF_1RD1LE_1LA0LG_0LB0RA_0LG---_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_14704_14 : ~halts (TM_from_str "1RB0RC_1RC0RG_0LD---_1LE1LD_0LF0LF_1RA0LB_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0LG_0RD---_1RE1RD_0RF0RF_1LA0RB_1LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B D [1] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.
