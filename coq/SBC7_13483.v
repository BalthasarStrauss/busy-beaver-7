(* SBC7_13483.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13483) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13483_00 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LE0LE_0RG1LF_0LB0LD_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD---_1RE0RE_0LG1RF_0RB0RD_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13483_01 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LE0LE_1LA1LF_0LB0LD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD---_1RE0RE_1RA1RF_0RB0RD_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13483_02 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LE0LE_1LA1LF_0LB0LD_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD---_1RE0RE_1RA1RF_0RB0RD_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13483_03 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LE0LE_1LF1LF_0LB0LD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD---_1RE0RE_1RF1RF_0RB0RD_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13483_04 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LE0LE_1LF1LF_0LB0LD_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD---_1RE0RE_1RF1RF_0RB0RD_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13483_05 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LE0LE_1LG1LF_0LB0LD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD---_1RE0RE_1RG1RF_0RB0RD_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13483_06 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LE0LE_1LG1LF_0LB0LD_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD---_1RE0RE_1RG1RF_0RB0RD_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13483_07 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LE0LE_1RB1LF_0LB0LD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD---_1RE0RE_1LB1RF_0RB0RD_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13483_08 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LE0LE_1RB1LF_0LB0LD_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD---_1RE0RE_1LB1RF_0RB0RD_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13483_09 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LE0LE_1RB1LF_0LB0LD_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD---_1RE0RE_1LB1RF_0RB0RD_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13483_10 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LE0LE_1RG1LF_0LB0LD_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD---_1RE0RE_1LG1RF_0RB0RD_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13483_11 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LC_0LE0RF_1RA1LC_1RB---_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13483_12 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LC_0LE0RF_1RF1LC_1RB---_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_13483_13 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LF_0RE1RC_---1RA_1RB1LD_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13483_14 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LF_1RE---_1RA0RD_1RG1LF_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
