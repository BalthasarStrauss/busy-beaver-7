(* SBC7_15906.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15906) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15906_00 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0RA1RG_0LA1LB_0RG0LD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15906_01 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0RD1LE_0LA1LB_0RG0LA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15906_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_1LA1RE_0LA0LG_0RC1RF_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_1RA1LE_0RA0RG_0LC1LF_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15906_03 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_1LA1RE_0LA0LG_0RC1RF_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_1RA1LE_0RA0RG_0LC1LF_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15906_04 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_1RA0RA_1RE0LF_0RG1LD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15906_05 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_1RA1RE_---0LF_0RG1LD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15906_06 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_1RA1RE_1RB0LF_0RG1LD_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15906_07 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0LE_0RF1LB_0RB0LB_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15906_08 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0LE_0RF1LB_0RB1LD_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15906_09 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0LE_0RF1RD_0RB1LD_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15906_10 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0LE_0RF1RD_0RB1LD_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15906_11 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0RA_0LF1LB_0RC0LD_0RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LG_0RA0LA_0RF1RB_0LC0RD_0LC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15906_12 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0RA_1RE1LF_0RC0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LG_0RA0LA_1LE1RF_0LC0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_15906_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0RB_0LF1LB_0RB0LB_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_15906_14 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_0LA0RB_0LF1LB_0RB1LD_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.
