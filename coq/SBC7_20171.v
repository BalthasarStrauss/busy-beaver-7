(* SBC7_20171.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20171) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20171_00 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RA0LB_1RE1RE_0RC0RF_0LE0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20171_01 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RA0LB_1RE1RF_0LD0RD_0RC0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20171_02 : ~halts (TM_from_str "1RB1RD_1LC1LA_1RD0LC_0LE0RA_1LG1LF_1LD0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RA_1LD0RC_0RE0LA_1RG1RF_1RD0RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_20171_03 : ~halts (TM_from_str "1RB1RD_1LC1LD_1LA0LB_1LF0LE_0RD0RG_1RA0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RD_1RA0RB_1RF0RE_0LD0LG_1LA0RC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D B [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_20171_04 : ~halts (TM_from_str "1RB1RD_1LC1LD_1LE0LD_1LC1RF_0RA1LB_0RG0RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=100111 d1=110111 d1a=11 *)
Lemma sbc7_20171_05 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RA1LB_0LG0RE_0LG0LF_0RD---_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RE_0LA1RB_0RG0LE_0RG0RF_0LD---_1LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C G [0] [1] [1;1;0] [1] [1;0;0;1;1;1] [1;1;0;1;1;1] [1;1;0;1;1;0] [1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_20171_06 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RA1LB_0LG0RE_0LG0LF_0RE---_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RE_0LA1RB_0RG0LE_0RG0RF_0LE---_1LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;1] [1] [1;1;0;0;1;1] [1;1;1;0;1;1] [1;0;1;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110011 d1=111111 d1a=111 *)
Lemma sbc7_20171_07 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RA1LB_0RF0RE_0LG0LF_1RC---_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RE_0LA1RB_0LF0LE_0RG0RF_1LC---_1LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;1] [1] [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110011 d1=111111 d1a=111 *)
Lemma sbc7_20171_08 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RA1LB_0RF0RE_0LG0RB_1LB---_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RE_0LA1RB_0LF0LE_0RG0LB_1RB---_1LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;1] [1] [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110011 d1=111111 d1a=111 *)
Lemma sbc7_20171_09 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RA1LB_0RF0RE_0LG0RB_1LE---_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RE_0LA1RB_0LF0LE_0RG0LB_1RE---_1LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;1] [1] [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110011 d1=111111 d1a=111 *)
Lemma sbc7_20171_10 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RA1LB_0RG0RE_0LG0LF_0RE---_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RE_0LA1RB_0LG0LE_0RG0RF_0LE---_1LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;1] [1] [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=100111 d1=111111 d1a=11 *)
Lemma sbc7_20171_11 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RA1LB_0RG0RE_0LG0LF_1RC---_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RE_0LA1RB_0LG0LE_0RG0RF_1LC---_1LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C G [0] [1] [1;1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110011 d1=111111 d1a=111 *)
Lemma sbc7_20171_12 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RA1LB_1RF0RE_0LG0RB_1LE---_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RE_0LA1RB_1LF0LE_0RG0LB_1RE---_1LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;1] [1] [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_20171_13 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RD1LB_0RA1RD_0LB0LF_1LD0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RE_0LD1RB_0LA1LD_0RB0RF_1RD0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [1] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_20171_14 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RD1LB_0RA1RD_0LB0LF_1RC0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RE_0LD1RB_0LA1LD_0RB0RF_1LC0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [1] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.
