(* SBC7_14672.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14672) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=110010 d1=110110 d1a=11 *)
Lemma sbc7_14672_00 : ~halts (TM_from_str "1RB0RC_1LC1LE_0LG1LD_0LE0RD_1RF1LC_0RA---_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RE_0RG1RD_0RE0LD_1LF1RC_0LA---_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E A [0] [0] [1;0;0] [0] [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_14672_01 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RF0LD_1LA0RC_0RA0LF_0RG0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RE_1LF0RD_1RA0LC_0LA0RF_0LG0RC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A D [1] [1] [0;1;1] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14672_02 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RF0LD_1LA1LE_0RA0LF_0RG0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RE_1LF0RD_1RA1RE_0LA0RF_0LG0RC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A C [0] [1] [1;0;1] [1] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14672_03 : ~halts (TM_from_str "1RB0RC_1LC1LF_0LD0RC_1RE1LA_0RB0LG_0RA0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_0RD0LC_1LE1RA_0LB0RG_0LA0RE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14672_04 : ~halts (TM_from_str "1RB0RC_1LC1LF_0LD0RC_1RE1LA_0RB0LG_0RC0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_0RD0LC_1LE1RA_0LB0RG_0LC0RE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14672_05 : ~halts (TM_from_str "1RB0RC_1LC1LF_0LE0LD_1LC1RB_0RA0RF_1RA1RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14672_06 : ~halts (TM_from_str "1RB0RC_1LC1LF_0LE0LD_1LC1RD_0RA0RF_1RA1RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14672_07 : ~halts (TM_from_str "1RB0RC_1LC1LF_0LE1LD_0RD0LB_0RA0RF_1RA1RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14672_08 : ~halts (TM_from_str "1RB0RC_1LC1LF_0LE1LD_0RD0LB_0RA0RG_---1RG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_14672_09 : ~halts (TM_from_str "1RB0RC_1LC1LF_0RE0LD_1LB0LF_0LB1LA_0RD1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_0LE0RD_1RB0RF_0RB1RA_0LD1LG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14672_10 : ~halts (TM_from_str "1RB0RC_1LC1LF_1LF1LD_0RE0LB_1LG0RF_1RA0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1RF1RD_0LE0RB_1RG0LF_1LA0RE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14672_11 : ~halts (TM_from_str "1RB0RC_1LC1LF_1LF1LD_0RE0LG_0LB0RF_1RA0LE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1RF1RD_0LE0RG_0RB0LF_1LA0RE_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14672_12 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RA1LD_0LE0LF_0LB0RC_0RE0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LA1RD_0RE0RF_0RB0LC_0LE0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14672_13 : ~halts (TM_from_str "1RB0RC_1LC1LG_0LE0LD_0RE---_1RF1LA_0RB0LC_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_0RE0RD_0LE---_1LF1RA_0LB0RC_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14672_14 : ~halts (TM_from_str "1RB0RC_1LC1LG_0LE0LD_0RE---_1RF1LB_0RB0LG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_0RE0RD_0LE---_1LF1RB_0LB0RG_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
