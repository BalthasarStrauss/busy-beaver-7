(* SBC7_13244.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13244) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13244_00 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RG_0LE0RB_1RB1RF_0LA---_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13244_01 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RG_1LE---_0LA0RF_0RE0LD_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD1LG_1RE---_0RA0LF_0LE0RD_0LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B E [0] [0] [0;1] [0] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13244_02 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RG_1RE0RB_1LA1LD_0LA---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=100101 d1=100100 d1a=- *)
Lemma sbc7_13244_03 : ~halts (TM_from_str "1RB0LB_0RC1LF_1RD1LD_1RE---_1LB0RF_0LG1RA_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RF_1LD1RD_1LE---_1RB0LF_0RG1LA_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C B G [0] [1] [1;1;0] [1] [1;0;0;1;0;1] [1;0;0;1;0;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13244_04 : ~halts (TM_from_str "1RB0LB_0RC1LF_1RD1RG_1LE---_1LF1RA_0LA0LG_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13244_05 : ~halts (TM_from_str "1RB0LB_0RC1LF_1RD1RG_1LE---_1LG1RA_0LA0LG_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13244_06 : ~halts (TM_from_str "1RB0LB_0RC1LF_1RD1RG_1LE0RB_1LF1RA_0LA0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13244_07 : ~halts (TM_from_str "1RB0LB_0RC1LG_0LD0RE_1RE0RA_1RF---_1LA0LD_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13244_08 : ~halts (TM_from_str "1RB0LB_0RC1LG_0LD0RE_1RE1LA_0RF---_1LG1RB_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13244_09 : ~halts (TM_from_str "1RB0LB_0RC1LG_0LD1RA_0RE---_1LF1LB_0LA0RD_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A B E [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13244_10 : ~halts (TM_from_str "1RB0LB_0RC1LG_0LD1RA_0RE---_1LF1LB_0RB0RD_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13244_11 : ~halts (TM_from_str "1RB0LB_0RC1LG_0LD1RA_0RE---_1LF1RA_0LA0RD_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A B E [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13244_12 : ~halts (TM_from_str "1RB0LB_0RC1LG_0LD1RA_0RE---_1LF1RA_0RB0RD_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13244_13 : ~halts (TM_from_str "1RB0LB_0RC1LG_0RD0LA_1LE0RC_1LF1RG_1LC---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RG_0LD0RA_1RE0LC_1RF1LG_1RC---_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13244_14 : ~halts (TM_from_str "1RB0LB_0RC1LG_0RD0LE_1LE0RE_0LF0RE_1RC1LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RG_0LD0RE_1RE0LE_0RF0LE_1LC1RA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
