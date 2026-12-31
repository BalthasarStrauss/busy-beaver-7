(* SBC7_13313.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13313) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13313_00 : ~halts (TM_from_str "1RB0LB_1LC---_1LD0LB_1RE0RG_0RA1RF_0LD0RE_1RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13313_01 : ~halts (TM_from_str "1RB0LB_1LC---_1LD0LB_1RE1LD_0RA1RF_0LG0RE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13313_02 : ~halts (TM_from_str "1RB0LB_1LC---_1LE1LD_0RA0RG_1RF1LE_0RD0RG_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13313_03 : ~halts (TM_from_str "1RB0LB_1LC---_1LE1LD_0RA0RG_1RF1LE_0RD1RC_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13313_04 : ~halts (TM_from_str "1RB0LB_1LC---_1LE1LD_0RA1RF_1RD0RG_0LE0RD_1RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13313_05 : ~halts (TM_from_str "1RB0LB_1LC---_1LF0LD_1RE0RB_0RC0LG_0RF1RG_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13313_06 : ~halts (TM_from_str "1RB0LB_1LC---_1RB1LD_1LE0RA_1RF0RC_1LE1RG_1RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_13313_07 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1LD_0RA0RG_0RD1LF_1RD1LE_1RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [1] [0] [1] [0] [1;0] [1;1] [1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13313_08 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1LD_0RA0RG_1RF1LE_0RD0RG_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13313_09 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1LD_0RA0RG_1RF1LE_0RD1RC_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13313_10 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1RD_0RA1LD_1RF0RF_0LC0LG_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13313_11 : ~halts (TM_from_str "1RB0LB_1LC---_1RE1RD_0RA1LD_1RG1RF_1RG0LG_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13313_12 : ~halts (TM_from_str "1RB0LB_1LC---_1RF0LD_0LE0RD_0RC0LB_1LA1RG_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_1LF0RD_0RE0LD_0LC0RB_1RA1LG_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13313_13 : ~halts (TM_from_str "1RB0LB_1LC---_1RF0LD_0LE0RG_0RC0LB_1LA0RG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_1LF0RD_0RE0LG_0LC0RB_1RA0LG_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13313_14 : ~halts (TM_from_str "1RB0LB_1LC---_1RF0LD_0LE0RG_0RC0LB_1LA0RG_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_1LF0RD_0RE0LG_0LC0RB_1RA0LG_1LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
