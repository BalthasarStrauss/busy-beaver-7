(* SBC7_19660.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19660) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19660_00 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RG_0LA1LG_1LF1LB_0LA0LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LG_0RA1RG_1RF1RB_0RA0RG_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19660_01 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RG_0LA1RF_0LF0LG_1LC0RE_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LG_0RA1LF_0RF0RG_1RC0LE_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19660_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RG_0RE0LE_0LF1RE_0RA1LC_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LG_0LE0RE_0RF1LE_0LA1RC_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19660_03 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RG_1LA0LA_1LF0LD_0LA0LA_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LG_1RA0RA_1RF0RD_0RA0RA_0LC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19660_04 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RG_1LA0LF_1LF1LB_0LA1LF_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LG_1RA0RF_1RF1RB_0RA1RF_0LD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E F [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19660_05 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LA1LB_0LF0LB_0RG0LD_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RF_0RA1RB_0RF0RB_0LG0RD_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19660_06 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LA1LB_0LF0LB_0RG0LD_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RF_0RA1RB_0RF0RB_0LG0RD_1LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19660_07 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LA1LB_0LF1LD_0RG0LD_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RF_0RA1RB_0RF1RD_0LG0RD_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19660_08 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LA1LB_0LF1LD_0RG0LD_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RF_0RA1RB_0RF1RD_0LG0RD_1LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19660_09 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RC_1LA0RF_1LB1LF_0LA0LG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LC_1RA0LF_1RB1RF_0RA0RG_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19660_10 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RC_1LA1RF_0LA0LG_0LA0RC_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LC_1RA1LF_0RA0RG_0RA0LC_0LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19660_11 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RC_1LA1RF_0LA0LG_0LA0RC_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LC_1RA1LF_0RA0RG_0RA0LC_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19660_12 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RC_1LA1RF_0LA0LG_0LA0RC_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LC_1RA1LF_0RA0RG_0RA0LC_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19660_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RC_1LA1RF_0LA0LG_0RD0RC_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LC_1RA1LF_0RA0RG_0LD0LC_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19660_14 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RD_0LA0RD_1LF0RA_1LG0LD_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LD_0RA0LD_1RF0LA_1RG0RD_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.
