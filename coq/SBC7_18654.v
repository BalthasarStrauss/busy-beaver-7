(* SBC7_18654.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18654) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=10001 d1=10101 d1a=101 *)
Lemma sbc7_18654_00 : ~halts (TM_from_str "1RB0LE_1RC1LD_1LB0RF_1LA1RA_---0LC_1RB0RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1] [1] [1;0;0;0;1] [1;0;1;0;1] [1;1;1;0;0] [1;0;1] [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=10001 d1=10101 d1a=101 *)
Lemma sbc7_18654_01 : ~halts (TM_from_str "1RB0LE_1RC1LD_1LB0RF_1LA1RA_---0LC_1RB0RG_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1] [1] [1;0;0;0;1] [1;0;1;0;1] [1;1;1;0;0] [1;0;1] [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18654_02 : ~halts (TM_from_str "1RB0LE_1RC1LE_0RD1LG_1LE1RB_0LB0RF_0RC0LD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18654_03 : ~halts (TM_from_str "1RB0LE_1RC1LE_0RD1RG_1LE1RB_0LB0RF_0RC0LD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18654_04 : ~halts (TM_from_str "1RB0LE_1RC1LE_1LD0RA_1RB0LA_0RF1RG_0LC---_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18654_05 : ~halts (TM_from_str "1RB0LE_1RC1LE_1LD0RA_1RC0LE_1LD1RF_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18654_06 : ~halts (TM_from_str "1RB0LE_1RC1LE_1LD0RA_1RC0LE_1LD1RF_0LD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18654_07 : ~halts (TM_from_str "1RB0LE_1RC1LE_1LD0RA_1RG0LA_0RF1RG_0LC---_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_18654_08 : ~halts (TM_from_str "1RB0LE_1RC1LE_1RD0RB_1LA0RF_---0LF_1RB0LG_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_18654_09 : ~halts (TM_from_str "1RB0LE_1RC1LE_1RD0RB_1LA0RF_---0LF_1RB0LG_1LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18654_10 : ~halts (TM_from_str "1RB0LE_1RC1LE_1RD1RD_1LA0RF_0LA1RD_1RG0RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18654_11 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD0LA_1LE0RE_0LB0LG_1LE0RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD0RA_1RE0LE_0RB0RG_1RE0LD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18654_12 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD0LA_1LE0RE_0LB0LG_1LE0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD0RA_1RE0LE_0RB0RG_1RE0LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18654_13 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD1LG_1LE0RE_0LB1RC_0LC1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD1RG_1RE0LE_0RB1LC_0RC1RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18654_14 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_0LA0LA_0RC1LD_---0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
