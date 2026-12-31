(* SBC7_19416.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19416) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19416_00 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0RE0LD_0RG1LF_0LA1RB_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LF_0LE0RD_0LG1RF_0RA1LB_0RF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19416_01 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0RE0LD_1RG1LF_0LA1RB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LF_0LE0RD_1LG1RF_0RA1LB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19416_02 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0RE0LG_0LF1LF_0LA1RB_0RG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LF_0LE0RG_0RF1RF_0RA1LB_0LG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19416_03 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0RE0LG_1RD1LF_0LA1RB_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LF_0LE0RG_1LD1RF_0RA1LB_0LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19416_04 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0RE0RG_0LA1LF_0LA1RB_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LF_0LE0LG_0RA1RF_0RA1LB_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19416_05 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE0LF_0RF1LC_0LA0LB_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE0RF_0LF1RC_0RA0RB_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19416_06 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE0LF_0RF1LC_0LA0LB_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE0RF_0LF1RC_0RA0RB_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_19416_07 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1LF_1LB1LF_0LA0LF_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1RF_1RB1RF_0RA0RF_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G F C [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_19416_08 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1LG_1LB1LF_0LA0LF_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1RG_1RB1RF_0RA0RF_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_19416_09 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1LG_1LB1LF_0LA0LG_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1RG_1RB1RF_0RA0RG_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19416_10 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0RE0LD_1RF1LF_0LA0LF_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0LE0RD_1LF1RF_0RA0RF_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19416_11 : ~halts (TM_from_str "1RB1LC_0RC---_1LD1LE_0LA0LE_0RF0LD_1RD0RG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD1RE_0RA0RE_0LF0RD_1LD0LG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19416_12 : ~halts (TM_from_str "1RB1LC_0RC---_1LD1LE_0LA0LE_0RF0LG_1RD0RG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD1RE_0RA0RE_0LF0RG_1LD0LG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19416_13 : ~halts (TM_from_str "1RB1LC_0RC---_1LD1LE_0LA0LE_0RF0LG_1RE0RD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD1RE_0RA0RE_0LF0RG_1LE0LD_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19416_14 : ~halts (TM_from_str "1RB1LC_0RC---_1LD1LE_0LA0RE_0RF0LF_0LD0RG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD1RE_0RA0LE_0LF0RF_0RD0LG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
