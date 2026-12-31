(* SBC7_19774.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19774) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19774_00 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RB1LD_1LE---_0LB0LG_1RB1LA_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0LB1RD_1RE---_0RB0RG_1LB1RA_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19774_01 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RC1LD_1RA---_0LG1LA_0RG1RB_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0LC1RD_1LA---_0RG1RA_0LG1LB_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A G [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19774_02 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RC1LD_1RA---_0LG1LA_0RG1RB_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0LC1RD_1LA---_0RG1RA_0LG1LB_1RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A G [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19774_03 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RF1LD_1LE---_0LB0LG_1RB1LA_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0LF1RD_1RE---_0RB0RG_1LB1RA_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_19774_04 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RG1LD_1LE---_1RB0LB_0RA0LC_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0LG1RD_1RE---_1LB0RB_0LA0RC_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19774_05 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA0LD_0RE0RF_0LC0LG_1RD0LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RA0RD_0LE0LF_0RC0RG_1LD0RA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19774_06 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LD0LC_0RA0LF_1RB---_1LC1RG_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RD0RC_0LA0RF_1LB---_1RC1LG_0RG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19774_07 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LD0LC_1RA0LF_---1RB_1LC1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RD0RC_1LA0RF_---1LB_1RC1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19774_08 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LE1LD_1LC---_1RB0LF_0LG0RA_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RE1RD_1RC---_1LB0RF_0RG0LA_0LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19774_09 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RA0LD_0RB---_0LG1LA_0RG1RB_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LA0RD_0LB---_0RG1RA_0LG1LB_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A G [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_19774_10 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RA0LD_0RB---_0LG1LA_0RG1RB_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LA0RD_0LB---_0RG1RA_0LG1LB_1RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E C [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19774_11 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RA1LD_1RA---_0LG1LA_0RG1RB_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LA1RD_1LA---_0RG1RA_0LG1LB_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A G [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19774_12 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RA1LD_1RA---_0LG1LA_0RG1RB_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LA1RD_1LA---_0RG1RA_0LG1LB_1RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A G [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19774_13 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RB1LD_1LE---_0LB0LG_1RB1LA_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LB1RD_1RE---_0RB0RG_1LB1RA_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19774_14 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RB1LD_1LE---_0LB0LG_1RB1LA_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LB1RD_1RE---_0RB0RG_1LB1RA_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
