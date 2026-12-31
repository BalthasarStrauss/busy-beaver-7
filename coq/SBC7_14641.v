(* SBC7_14641.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14641) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_14641_00 : ~halts (TM_from_str "1RB0RC_1LA0RG_0LD1LC_1LE---_0LF0LB_0LB0RD_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LG_0RD1RC_1RE---_0RF0RB_0RB0LD_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_14641_01 : ~halts (TM_from_str "1RB0RC_1LA0RG_0LD1LC_1LE---_0LF0LF_0LB0RD_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LG_0RD1RC_1RE---_0RF0RF_0RB0LD_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_14641_02 : ~halts (TM_from_str "1RB0RC_1LA0RG_0LD1LC_1LE---_0LF0LF_0LB0RD_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LG_0RD1RC_1RE---_0RF0RF_0RB0LD_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_14641_03 : ~halts (TM_from_str "1RB0RC_1LA0RG_0LD1LC_1LE---_1LF0LB_1RG1LF_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LG_0RD1RC_1RE---_1RF0RB_1LG1RF_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14641_04 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB0LD_1RE0LF_1LD---_1LA0LB_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14641_05 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0LE---_0RF0LE_0LB---_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14641_06 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0LE---_0RF0LE_0LB1RA_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14641_07 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0LE---_0RF0LE_0LB1RD_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14641_08 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0LE---_0RF1LE_0LB0LB_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14641_09 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0LE---_0RF1LE_1RE0LB_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14641_10 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0LE---_1RF0LE_0LF1LA_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14641_11 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0LE1LA_1RF0RF_0LD---_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14641_12 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0RE0LB_1RC1LF_0LD---_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14641_13 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_1LE---_0RF1RF_1LA0LF_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14641_14 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_1RE---_0LF1LF_1LA0LF_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
