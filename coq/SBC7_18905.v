(* SBC7_18905.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18905) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18905_00 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RG1LD_0LE---_1LA0LE_1RA1RD_0RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18905_01 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RG1LD_0LE---_1LA0LE_1RA1RD_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18905_02 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RG1LD_0LE---_1LA0LE_1RA1RD_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18905_03 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RG1LD_0LE---_1LA0LE_1RA1RD_1LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18905_04 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RG1LD_0LE---_1LA0LG_1RA1RD_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18905_05 : ~halts (TM_from_str "1RB0RC_1LA0RF_1LD1LC_1LE0LG_0LB0LD_1RB1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LF_1RD1RC_1RE0RG_0RB0RD_1LB1RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18905_06 : ~halts (TM_from_str "1RB0RC_1LA0RF_1LD1LC_1LE0LG_0LB0LD_1RB1LF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LF_1RD1RC_1RE0RG_0RB0RD_1LB1RF_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18905_07 : ~halts (TM_from_str "1RB0RC_1LA0RF_1LD1LC_1LE1LG_0LB0LD_1RB1LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LF_1RD1RC_1RE1RG_0RB0RD_1LB1RA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18905_08 : ~halts (TM_from_str "1RB0RC_1LA0RF_1LD1LC_1LE1LG_0LB0LD_1RB1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LF_1RD1RC_1RE1RG_0RB0RD_1LB1RF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18905_09 : ~halts (TM_from_str "1RB0RC_1LA0RF_1LG1LD_0LE---_1LA0LE_1RA1RD_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18905_10 : ~halts (TM_from_str "1RB0RC_1LA0RG_---1LD_0LE0RF_0RF0LB_1LB0RB_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18905_11 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0LE---_0RF0LB_0LB---_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18905_12 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0LE---_0RF0LB_0LB1RD_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18905_13 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0LE---_0RF0LB_1LE0LB_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18905_14 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0LE---_0RF0LB_1RF1LE_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
