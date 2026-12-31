(* SBC7_17691.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17691) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17691_00 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RF_0LE0LD_1LB1LC_0LA1RB_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LF_0RE0RD_1RB1RC_0RA1LB_0RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17691_01 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_0RA0RD_1LG0LG_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_0LA0LD_1RG0RG_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17691_02 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_1LE0LF_0RE0RB_1LG0LG_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_1RE0RF_0LE0LB_1RG0RG_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17691_03 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LE_1LE0LE_0RE1LF_1LG0LD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RE_1RE0RE_0LE1RF_1RG0RD_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17691_04 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LF_1LE0LC_0LA1LF_0LG0LD_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RF_1RE0RC_0RA1RF_0RG0RD_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17691_05 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LF_1LE0LE_0LA1LF_0LG0LD_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RF_1RE0RE_0RA1RF_0RG0RD_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17691_06 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LF_1LE0LE_0RE1LF_1LG0LD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RF_1RE0RE_0LE1RF_1RG0RD_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17691_07 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RF_1LE0LG_0RB1LF_0LB0LA_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LF_1RE0RG_0LB1RF_0RB0RA_0RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B E [0] [0] [1;0] [0] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17691_08 : ~halts (TM_from_str "1RB---_0RC1RD_1LA0RA_1LE1RD_1LG1LF_1RB0LE_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RA0LA_1RE1LD_1RG1RF_1LB0RE_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17691_09 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0LE_0LE1RB_0RA1LF_0LG0LA_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0RE_0RE1LB_0LA1RF_0RG0RA_0LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17691_10 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0LE_0LE1RB_0RA1LF_0LG0LA_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0RE_0RE1LB_0LA1RF_0RG0RA_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_17691_11 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0LG_0LE1LC_0RA1LF_1LG0LA_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0RG_0RE1RC_0LA1RF_1RG0RA_0LD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17691_12 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0RF_1LE1RD_1LG1LF_1RB0LE_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0LF_1RE1LD_1RG1RF_1LB0RE_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17691_13 : ~halts (TM_from_str "1RB---_0RC1RD_1RD0RA_1LE1RD_1LG1LF_1RB0LE_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1LD0LA_1RE1LD_1RG1RF_1LB0RE_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17691_14 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0RG_1LB0RE_0LA0LF_0LD1LC_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD0LG_1RB0LE_0RA0RF_0RD1RC_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
