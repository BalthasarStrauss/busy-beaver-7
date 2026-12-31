(* SBC7_19963.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19963) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19963_00 : ~halts (TM_from_str "1RB1LG_0RC1RC_0RD0LG_0LE0RD_1LF1LC_1LA---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LC_0LD0RG_0RE0LD_1RF1RC_1RA---_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19963_01 : ~halts (TM_from_str "1RB1LG_0RC1RC_0RD0LG_0LE0RD_1LF1LF_1LA---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LC_0LD0RG_0RE0LD_1RF1RF_1RA---_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19963_02 : ~halts (TM_from_str "1RB1LG_0RC1RC_0RD0LG_0LE0RD_1LF1RG_1LA---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LC_0LD0RG_0RE0LD_1RF1LG_1RA---_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19963_03 : ~halts (TM_from_str "1RB1LG_0RC1RD_0LD1RB_1RE0LF_1LD1LG_1LB1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_0RD1LB_1LE0RF_1RD1RG_1RB1RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_19963_04 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA---_0RE0LE_1RF0RB_0LA0RG_0LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D E [0] [1] [1;0;0] [1] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=011111 d1=111111 d1a=11 *)
Lemma sbc7_19963_05 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA0LG_1LE0RF_1LC1LE_0RA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_1RA0RG_1RE0LF_1RC1RE_0LA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E A [1] [1] [1;0;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=011111 d1=111111 d1a=11 *)
Lemma sbc7_19963_06 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA0LG_1LE0RF_1LC1LE_0RA1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_1RA0RG_1RE0LF_1RC1RE_0LA1RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E A [1] [1] [1;0;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=11 *)
Lemma sbc7_19963_07 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LB1LD_1LE---_1LA0LE_1LB0RA_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LF_1RB1RD_1RE---_1RA0RE_1RB0LA_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=11 *)
Lemma sbc7_19963_08 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD0LB_1LE---_1LA0LE_1LB0RA_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD0RB_1RE---_1RA0RE_1RB0LA_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19963_09 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD1RE_0LE0RB_1RB0LB_0LA---_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19963_10 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD1RF_1LE---_1LA0LE_0LF0RB_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD1LF_1RE---_1RA0RE_0RF0LB_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G E [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_19963_11 : ~halts (TM_from_str "1RB1LG_0RC1RG_1LD0RD_0LE0LF_0RA0LF_1LD0RE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19963_12 : ~halts (TM_from_str "1RB1LG_1LB0LC_1RD0LA_0RE---_0LA1RF_0RG0LC_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19963_13 : ~halts (TM_from_str "1RB1LG_1LB0LC_1RD0LA_0RE---_0LA1RF_0RG1RG_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19963_14 : ~halts (TM_from_str "1RB1LG_1LB0LC_1RD0LA_0RE---_1LG1RF_0RG0LA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
