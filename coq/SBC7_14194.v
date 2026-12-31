(* SBC7_14194.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14194) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14194_00 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LG_0RE---_0LA0RF_0LC1LD_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RG_0LE---_0RA0LF_0RC1RD_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14194_01 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LG_0RE---_1LF0RF_0LC1LD_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RG_0LE---_1RF0LF_0RC1RD_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14194_02 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LG_0RE---_1LF0RF_0LC1LD_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RG_0LE---_1RF0LF_0RC1RD_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14194_03 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LG_0RE1RF_1LF1RD_0LC---_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RG_0LE1LF_1RF1LD_0RC---_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14194_04 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LG_1RE---_1LB1LF_0LC0RF_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RG_1LE---_1RB1RF_0RC0LF_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14194_05 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1RG_0RE---_0LA0RF_0LC1LD_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1LG_0LE---_0RA0LF_0RC1RD_0RG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14194_06 : ~halts (TM_from_str "1RB0LF_1LB0RC_---1RD_1RE0RG_1LE1LA_0LD0RA_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0LC_---1LD_1LE0LG_1RE1RA_0RD0LA_1RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14194_07 : ~halts (TM_from_str "1RB0LF_1LB0RC_---1RD_1RE0RG_1LE1LA_0LD0RA_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0LC_---1LD_1LE0LG_1RE1RA_0RD0LA_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14194_08 : ~halts (TM_from_str "1RB0LF_1LB0RC_0LE0RD_1LA0LA_1RD1LG_0RD1LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0LC_0RE0LD_1RA0RA_1LD1RG_0LD1RC_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14194_09 : ~halts (TM_from_str "1RB0LF_1LB0RC_0LE0RD_1LA0RD_1RD0LG_0RD1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0LC_0RE0LD_1RA0LD_1LD0RG_0LD1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14194_10 : ~halts (TM_from_str "1RB0LF_1LB0RC_0LE0RD_1LA0RG_1RD0LG_0RD1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0LC_0RE0LD_1RA0LG_1LD0RG_0LD1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14194_11 : ~halts (TM_from_str "1RB0LF_1LB0RC_0RD1RD_1LE1RA_1LG0LF_1LD0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14194_12 : ~halts (TM_from_str "1RB0LF_1LB0RC_1LF1LD_0RE1LC_1LA0RE_0LD1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0LC_1RF1RD_0LE1RC_1RA0LE_0RD1LG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14194_13 : ~halts (TM_from_str "1RB0LF_1LB0RC_1LF1RD_1RE0RC_1LE1LA_0LD0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0LC_1RF1LD_1LE0LC_1RE1RA_0RD0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_14194_14 : ~halts (TM_from_str "1RB0LF_1LB0RC_1RA1LD_0LC0LE_0RC0LG_---1RG_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C A [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.
