(* SBC7_14394.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14394) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14394_00 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RE0LD_1RC1LE_0LA1RF_0RE1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LE0RD_1LC1RE_0RA1LF_0LE1RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14394_01 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RF0LD_1LA0RF_1RD---_0RB0LD_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14394_02 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RF0LD_1LA0RF_1RD---_0RB0LD_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14394_03 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_0LC---_1RF0RA_0LE0LB_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0RD_0RC---_1LF0LA_0RE0RB_1RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14394_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_0RC1LE_0LA0RF_0LD0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0RD_0LC1RE_0RA0LF_0RD0LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14394_05 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_0RC1LE_0LA0RF_1LA0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0RD_0LC1RE_0RA0LF_1RA0LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14394_06 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_0RC1LE_0LA0RF_1LD0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0RD_0LC1RE_0RA0LF_1RD0LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14394_07 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_0RC1LE_0LA0RF_1LD0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0RD_0LC1RE_0RA0LF_1RD0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14394_08 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_0RC1LE_0LA1RF_0RE1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0RD_0LC1RE_0RA1LF_0LE1RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14394_09 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_1LA---_0LF1RE_0RB0RA_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0RD_1RA---_0RF1LE_0LB0LA_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14394_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA1LD_0LB0RD_1RF0LD_0RA0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA1RD_0RB0LD_1LF0RD_0LA0RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14394_11 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA1LD_0RB1LF_1RB1LF_1RE0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA1RD_0LB1RF_1LB1RF_1LE0RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14394_12 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA1LD_1LC---_1RB0RF_0RA0LF_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA1RD_1RC---_1LB0LF_0LA0RF_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14394_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA1LD_1LC---_1RD0RF_0RA0LF_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA1RD_1RC---_1LD0LF_0LA0RF_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14394_14 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LB0LD_1LA0LF_0RB0LF_0RD1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RB0RD_1RA0RF_0LB0RF_0LD1RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
