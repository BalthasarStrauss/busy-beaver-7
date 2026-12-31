(* SBC7_15676.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15676) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15676_00 : ~halts (TM_from_str "1RB1LD_0LC0RG_1LA1RD_1LE---_0LG0LF_0RB1LA_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LG_1RA1LD_1RE---_0RG0RF_0LB1RA_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15676_01 : ~halts (TM_from_str "1RB1LD_0LC0RG_1RF0LD_0RE1RB_1LB1RC_0RE0LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15676_02 : ~halts (TM_from_str "1RB1LD_0LC0RG_1RF0LD_0RE1RB_1LB1RC_0RE1LA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_15676_03 : ~halts (TM_from_str "1RB1LD_0LC1LA_1LF0LD_0RE---_1LC0RG_1RF1LB_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RA_1RF0RD_0LE---_1RC0LG_1LF1RB_1LB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C F [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15676_04 : ~halts (TM_from_str "1RB1LD_0LC1LB_1RD1LA_0RE---_0LF0RF_1LG0RB_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RB_1LD1RA_0LE---_0RF0LF_1RG0LB_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15676_05 : ~halts (TM_from_str "1RB1LD_0LC1LB_1RD1LA_0RE---_0LF0RF_1LG0RB_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RB_1LD1RA_0LE---_0RF0LF_1RG0LB_1RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_15676_06 : ~halts (TM_from_str "1RB1LD_0LC1LB_1RD1LA_0RE---_0LG0RF_1LG0RB_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RB_1LD1RA_0LE---_0RG0LF_1RG0LB_1RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_15676_07 : ~halts (TM_from_str "1RB1LD_0LC1LB_1RD1LA_0RE---_0LG0RF_1LG0RB_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RB_1LD1RA_0LE---_0RG0LF_1RG0LB_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_15676_08 : ~halts (TM_from_str "1RB1LD_0LC1LB_1RD1LA_0RE---_1LA0RF_0RG0RB_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RB_1LD1RA_0LE---_1RA0LF_0LG0LB_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_15676_09 : ~halts (TM_from_str "1RB1LD_0LC1LB_1RD1LA_0RE---_1LA0RF_0RG0RB_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RB_1LD1RA_0LE---_1RA0LF_0LG0LB_1RE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_15676_10 : ~halts (TM_from_str "1RB1LD_0LC1LB_1RD1LA_0RE---_1LF0RF_1LG0RB_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RB_1LD1RA_0LE---_1RF0LF_1RG0LB_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15676_11 : ~halts (TM_from_str "1RB1LD_0LC1LB_1RD1LA_0RE---_1LF0RF_1LG0RB_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RB_1LD1RA_0LE---_1RF0LF_1RG0LB_1RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_15676_12 : ~halts (TM_from_str "1RB1LD_0LC1LB_1RD1LA_0RE---_1LF0RF_1LG0RB_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RB_1LD1RA_0LE---_1RF0LF_1RG0LB_1RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_15676_13 : ~halts (TM_from_str "1RB1LD_0LC1LB_1RD1LA_0RE---_1LF0RF_1RG0RB_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RB_1LD1RA_0LE---_1RF0LF_1LG0LB_1RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15676_14 : ~halts (TM_from_str "1RB1LD_0LC1LB_1RD1LA_0RE---_1LF1RF_1LC0LG_0RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RB_1LD1RA_0LE---_1RF1LF_1RC0RG_0LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.
