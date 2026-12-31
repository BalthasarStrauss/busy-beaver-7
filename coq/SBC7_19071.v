(* SBC7_19071.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19071) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_19071_00 : ~halts (TM_from_str "1RB0RF_0LC---_0RF1RD_1LE0LC_1RA0LD_1RG0RB_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19071_01 : ~halts (TM_from_str "1RB0RF_0LC---_0RF1RD_1LE0LC_1RA0LD_1RG0RF_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19071_02 : ~halts (TM_from_str "1RB0RF_0LC---_1LC0LD_1LE1RC_1RA0LF_1LD1RG_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1RC0RD_1RE1LC_1LA0RF_1RD1LG_0RG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19071_03 : ~halts (TM_from_str "1RB0RF_0LC---_1LD0LB_0LE0RA_1RF0LF_0RG0RB_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19071_04 : ~halts (TM_from_str "1RB0RF_0LC---_1LD0LC_0LE0RA_1RF0LF_0RG0RB_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19071_05 : ~halts (TM_from_str "1RB0RF_0LC---_1LD0LC_1RE0LG_1LC0RF_1RD0RA_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1RD0RC_1LE0RG_1RC0LF_1LD0LA_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C A [1] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19071_06 : ~halts (TM_from_str "1RB0RF_0LC---_1LD0LC_1RE0LG_1LC0RF_1RD0RB_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1RD0RC_1LE0RG_1RC0LF_1LD0LB_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19071_07 : ~halts (TM_from_str "1RB0RF_0LC---_1LD0LC_1RE0LG_1LC0RF_1RD0RB_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1RD0RC_1LE0RG_1RC0LF_1LD0LB_1LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19071_08 : ~halts (TM_from_str "1RB0RF_0LC---_1LD0LD_0LE0RA_1RF0LF_0RG0RB_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19071_09 : ~halts (TM_from_str "1RB0RF_0LC---_1LD0RB_0LE0RA_1RF0LF_0RG0RB_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19071_10 : ~halts (TM_from_str "1RB0RF_0LC---_1LD0RC_0LE0RA_1RF0LF_0RG0RB_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19071_11 : ~halts (TM_from_str "1RB0RF_0LC---_1LD0RD_0LE0RA_1RF0LF_0RG0RB_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19071_12 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1LB_0LE0RA_1RF0LF_0RG0RB_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19071_13 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1LC_0LE0RA_1RF0LF_0RG0RB_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19071_14 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1LD_0LE0RA_1RF0LF_0RG0RB_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
