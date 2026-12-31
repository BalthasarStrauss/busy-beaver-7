(* SBC7_19943.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19943) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19943_00 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RG_0RE0LC_1LF0RF_0LA1RB_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LG_0LE0RC_1RF0LF_0RA1LB_1RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19943_01 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RG_0RE0LC_1LF1RB_0LA1LD_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LG_0LE0RC_1RF1LB_0RA1RD_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19943_02 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RG_0RE0LE_1LF0RF_0LA1RB_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LG_0LE0RE_1RF0LF_0RA1LB_1RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19943_03 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RG_0RE0LE_1LF1LB_0LA1RD_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LG_0LE0RE_1RF1RB_0RA1LD_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19943_04 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RG_0RE0LE_1LF1RB_0LA1LD_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LG_0LE0RE_1RF1LB_0RA1RD_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19943_05 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RG_0RE1LD_1LF0LC_0LA1RB_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LG_0LE1RD_1RF0RC_0RA1LB_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D G [0] [1] [0;0;1] [1] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19943_06 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RG_0RE1LD_1LF0LE_0LA1RB_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LG_0LE1RD_1RF0RE_0RA1LB_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D G [0] [1] [0;0;1] [1] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19943_07 : ~halts (TM_from_str "1RB1LG_0RC---_0LD1LD_0RE0LE_1LF0RG_0LA1RB_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD1RD_0LE0RE_1RF0LG_0RA1LB_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19943_08 : ~halts (TM_from_str "1RB1LG_0RC---_0LD1LD_0RE0LF_1LF0RF_0LA1RD_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD1RD_0LE0RF_1RF0LF_0RA1LD_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1111 d1a=1111 *)
Lemma sbc7_19943_09 : ~halts (TM_from_str "1RB1LG_0RC---_0RD---_0RE0RF_1LE0LF_0LA0LF_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD---_0LE0LF_1RE0RF_0RA0RF_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19943_10 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LD_0RE0RF_1LF0LF_0LA0LF_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RD_0LE0LF_1RF0RF_0RA0RF_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19943_11 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LD_0RE0RF_1LF0LF_0LA1LD_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RD_0LE0LF_1RF0RF_0RA1RD_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19943_12 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LD_0RE1RB_1LF0LF_0LA1LD_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RD_0LE1LB_1RF0RF_0RA1RD_0RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0100 d1=1111 d1a=1111 *)
Lemma sbc7_19943_13 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LF_0RE0RF_1LE1LB_0LA1LB_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RF_0LE0LF_1RE1RB_0RA1RB_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [0;1] [1] [0;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0100 d1=1111 d1a=1111 *)
Lemma sbc7_19943_14 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LF_0RE0RF_1LE1LB_0LA1LB_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RF_0LE0LF_1RE1RB_0RA1RB_0RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [0;1] [1] [0;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.
