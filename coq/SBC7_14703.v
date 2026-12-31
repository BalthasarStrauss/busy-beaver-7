(* SBC7_14703.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14703) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14703_00 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LC_1LE1RG_0LB0LA_0LD---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14703_01 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LE_1LE1RD_0LB1RF_0LG0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14703_02 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LE_1LE1RD_0LB1RG_0LG---_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14703_03 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LE_1LE1RG_0LB0LC_1LB---_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14703_04 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LE_1LE1RG_0LB0LC_1LB---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14703_05 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LE_1LE1RG_0LB0LC_1LB---_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14703_06 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LE_1LE1RG_0LB0LC_1LB---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14703_07 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LE_1LE1RG_0LB0LC_1LB---_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14703_08 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LE_1LE1RG_0LB0LC_1LB---_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14703_09 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LE_1LE1RG_0LB0LC_1LB---_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14703_10 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LE_1LE1RG_0LB0LC_1LB---_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14703_11 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LE_1LE1RG_0LB0LC_1LB---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14703_12 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LE_1LE1RG_0LB0LC_1LB---_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14703_13 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LE_1LE1RG_0LB0LC_1LB---_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14703_14 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LE_1LE1RG_0LB0LC_1LB---_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
