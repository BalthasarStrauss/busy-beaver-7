(* SBC7_19152.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19152) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19152_00 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_1LE1LC_0RD1RC_0LC---_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19152_01 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_1LE1LC_0RD1RC_0LC---_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19152_02 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_1LE1LC_0RD1RG_0LC---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19152_03 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_1LE1LC_1RA1RC_0LC---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19152_04 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_1LE1LC_1RA1RC_0LC---_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19152_05 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_1LE1LC_1RA1RC_0LC---_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19152_06 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_1LE1LC_1RA1RC_0LE---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19152_07 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_1LE1LC_1RA1RC_0LE---_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19152_08 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_1LE1LC_1RA1RG_0LC---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1111 *)
Lemma sbc7_19152_09 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_1LE1LC_1RE1RC_0LC---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1111 *)
Lemma sbc7_19152_10 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_1LE1LC_1RE1RC_0LC---_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_19152_11 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_1LE1LC_1RE1RC_0LC---_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19152_12 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RD0LC_1LE---_0LG0LF_1RA0RD_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_1LD0RC_1RE---_0RG0RF_1LA0LD_1LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19152_13 : ~halts (TM_from_str "1RB0RF_1RC---_0LD---_1LG1RE_1RF0LF_0RD0RC_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110011 d1=111111 d1a=111 *)
Lemma sbc7_19152_14 : ~halts (TM_from_str "1RB0RF_1RC---_0RD1LE_1RE1RA_1LC1LF_0LG0RE_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_0LD1RE_1LE1LA_1RC1RF_0RG0LE_1LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E C [0] [1] [1;0;1] [1] [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.
