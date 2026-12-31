(* SBC7_16704.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16704) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16704_00 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_0LF1LG_1RG1RD_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16704_01 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_0LF1RC_1RG1LE_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E C G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16704_02 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_0LF1RC_1RG1RD_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16704_03 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_1LF0LF_1RE1RG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16704_04 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_1LF0RA_1RE1LG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16704_05 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_1LF0RA_1RE1LG_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16704_06 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_1LF0RA_1RE1LG_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16704_07 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_1LF0RA_1RE1RC_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16704_08 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_1LF0RA_1RE1RC_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16704_09 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_1LF0RA_1RE1RG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16704_10 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_1LF0RF_1RE1LG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16704_11 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_1LF0RF_1RE1LG_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16704_12 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_1LF0RF_1RE1LG_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16704_13 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_1LF0RF_1RE1RC_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16704_14 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_1LF0RF_1RE1RC_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
