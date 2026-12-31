(* SBC7_19073.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19073) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19073_00 : ~halts (TM_from_str "1RB0RF_0LC---_1RF0LD_0RE0LD_1LB1RC_0RE1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19073_01 : ~halts (TM_from_str "1RB0RF_0LC---_1RF0LD_0RE0LF_1LB1RC_0RE1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19073_02 : ~halts (TM_from_str "1RB0RF_0LC---_1RF0LD_0RE0RG_1LB1RC_0RE1LG_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19073_03 : ~halts (TM_from_str "1RB0RF_0LC---_1RF0LD_1LE0RG_1RA1LC_1RD0LG_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19073_04 : ~halts (TM_from_str "1RB0RF_0LC---_1RF0RD_0LE0RA_0LF0RD_0RG1LD_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19073_05 : ~halts (TM_from_str "1RB0RF_0LC---_1RF1RD_0LE0RA_0LF0RD_0RG1LD_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19073_06 : ~halts (TM_from_str "1RB0RF_0LC---_1RF1RD_0LE0RA_1LD0LF_0RG0RD_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19073_07 : ~halts (TM_from_str "1RB0RF_0LC---_1RG0LD_0RE0LD_1LF1RC_0LC0RG_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19073_08 : ~halts (TM_from_str "1RB0RF_0LC---_1RG0LD_0RE0LG_1LF1RC_0LC0RG_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19073_09 : ~halts (TM_from_str "1RB0RF_0LC0LB_1RF1LD_1LE0RE_0LC0LG_0RD1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RB_1LF1RD_1RE0LE_0RC0RG_0LD1RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19073_10 : ~halts (TM_from_str "1RB0RF_0LC0LC_---1LD_0LE1LD_1RE1RA_1RG0RG_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19073_11 : ~halts (TM_from_str "1RB0RF_0LC0LC_0LD1LC_1RE1RA_1RD---_0RG0RD_1LB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19073_12 : ~halts (TM_from_str "1RB0RF_0LC0LC_1RF0LD_1RE0LD_1LB1RC_0RE1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19073_13 : ~halts (TM_from_str "1RB0RF_0LC0LC_1RF0LD_1RE0LF_1LB1RC_0RE1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19073_14 : ~halts (TM_from_str "1RB0RF_0LC0LD_---0RD_1RE0RG_1LF1RA_0LG0LF_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RD_---0LD_1LE0LG_1RF1LA_0RG0RF_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F D [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.
