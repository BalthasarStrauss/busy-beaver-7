(* SBC7_19156.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19156) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19156_00 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1LE0LF_0LB0RA_0RG---_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19156_01 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1LE0LF_0LB0RA_0RG---_1RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19156_02 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1LE1LF_0LB0RA_0RG---_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19156_03 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1LE1LF_0LB0RA_0RG---_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19156_04 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1LE1LF_0LB0RA_0RG---_1LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19156_05 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1LE1LF_0LB0RA_0RG---_1RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19156_06 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1LE1RB_1RF0RA_0RD1LG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19156_07 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1LE1RF_0LB0RG_0RE1LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110011 d1=111111 d1a=111 *)
Lemma sbc7_19156_08 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1RE1RA_1LC1LF_0LB0RG_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RC_0LD1RE_1LE1LA_1RC1RF_0RB0LG_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E C [0] [1] [1;0;1] [1] [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19156_09 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1RF_0RE---_1LA0LG_1LB1RG_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19156_10 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1RF_1LE1RB_0LB0RA_0LG---_0RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19156_11 : ~halts (TM_from_str "1RB0RF_1RC0LC_1LD1RE_0LE0RB_1RF1LD_0RC1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19156_12 : ~halts (TM_from_str "1RB0RF_1RC0LC_1RD1LB_0RE---_1LB1LF_1LG1RA_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19156_13 : ~halts (TM_from_str "1RB0RF_1RC0LC_1RD1LD_1LE1RG_1RA1LA_1LB0RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19156_14 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LB---_0LE1LD_1RE1RA_1RG0RE_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
