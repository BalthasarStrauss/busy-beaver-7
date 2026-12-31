(* SBC7_19221.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19221) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_19221_00 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LF0LD_1LE0LF_1LB0LA_0RG---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RF0RD_1RE0RF_1RB0RA_0LG---_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A F [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19221_01 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LF0LD_1LE1RB_0LB0LG_0RB1RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RF0RD_1RE1LB_0RB0RG_0LB1LD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19221_02 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LF1RD_1RG0LE_0RC0LE_0LD---_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19221_03 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RA0LD_1LE1LA_0LF0LF_0LC1RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LA0RD_1RE1RA_0RF0RF_0RC1LB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19221_04 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RA0LD_1LE1LA_0LF0LG_0LC---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LA0RD_1RE1RA_0RF0RG_0RC---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19221_05 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RA0LD_1LE1LA_0LF0LG_0RA---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LA0RD_1RE1RA_0RF0RG_0LA---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19221_06 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RE0LD_1LE---_1LF0LF_0LC1RG_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LE0RD_1RE---_1RF0RF_0RC1LG_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19221_07 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RE0LD_1LE0RA_1LF0LF_0LC1RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LE0RD_1RE0LA_1RF0RF_0RC1LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19221_08 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RE0LD_1LE1RB_1LF0LF_0LC0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LE0RD_1RE1LB_1RF0RF_0RC0LD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19221_09 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RF0LD_1LE1LB_1LC0LF_0LC1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LF0RD_1RE1RB_1RC0RF_0RC1LD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19221_10 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RG0LD_1LE0RA_1LF0LF_0LC1RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LG0RD_1RE0LA_1RF0RF_0RC1LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19221_11 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LD1LA_0RA1LE_0LF0LA_1RB0LC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LB_0RD1RA_0LA1RE_0RF0RA_1LB0RC_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19221_12 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LD1LA_0RE0LA_1RF0LC_1LD0RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LB_0RD1RA_0LE0RA_1LF0RC_1RD0LB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19221_13 : ~halts (TM_from_str "1RB0RG_1LC0RC_0LB1RD_0LF0RE_1LF---_1LA1RA_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19221_14 : ~halts (TM_from_str "1RB0RG_1LC0RC_0LE0LD_0RE---_1RF1LB_0RB1LA_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LC_0RE0RD_0LE---_1LF1RB_0LB1RA_0RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
