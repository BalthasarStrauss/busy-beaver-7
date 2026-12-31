(* SBC7_18774.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18774) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18774_00 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0RF_0LF0LE_1RD1LC_0LA1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA0LF_0RF0RE_1LD1RC_0RA1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18774_01 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0RF_0LF0LE_1RD1LC_0LE1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA0LF_0RF0RE_1LD1RC_0RE1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18774_02 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0RF_0LF0LE_1RD1LC_0LE1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA0LF_0RF0RE_1LD1RC_0RE1LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18774_03 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0RF_0RC0LE_1RD1LC_0LA1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA0LF_0LC0RE_1LD1RC_0RA1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18774_04 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0RF_0RC0LE_1RD1LC_0LE1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA0LF_0LC0RE_1LD1RC_0RE1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18774_05 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0RF_1RB0LE_0RF1LC_0LD1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA0LF_1LB0RE_0LF1RC_0RD1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18774_06 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0RF_1RB0LE_0RF1LC_0LD1RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA0LF_1LB0RE_0LF1RC_0RD1LB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18774_07 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0RF_1RB0LE_1RB1LC_0LD1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA0LF_1LB0RE_1LB1RC_0RD1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18774_08 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0RF_1RC1RE_0RG1LB_0RD0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18774_09 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0RG_---0LE_1RB1LF_1LA1LB_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA0LG_---0RE_1LB1RF_1RA1RB_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18774_10 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA1RD_0RF0LE_1RB1LA_1RC0RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18774_11 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LD1RF_0LE0RG_1LF0LF_1RA0LB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18774_12 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LD1RF_0LE0RG_1RB0LB_0RD0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18774_13 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LD1RG_0LE---_0RF1RF_0LA0RA_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18774_14 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LD1RG_0RE---_0RF1LF_0LA0RA_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
