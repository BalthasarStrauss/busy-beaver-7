(* SBC7_15754.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15754) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_15754_00 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD1RE_0LE---_0LF0LB_1LB1RG_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD1LE_0RE---_0RF0RB_1RB1LG_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_15754_01 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD1RG_0LE---_0LF0LB_1RC1LB_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD1LG_0RE---_0RF0RB_1LC1RB_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_15754_02 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD1RG_0LE---_0LF0LB_1RE1LB_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD1LG_0RE---_0RF0RB_1LE1RB_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_15754_03 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD1RG_0LE---_0LF0LF_1LB1LG_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD1LG_0RE---_0RF0RF_1RB1RG_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_15754_04 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD1RG_0LE---_0LF0RD_1LB1LG_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD1LG_0RE---_0RF0LD_1RB1RG_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_15754_05 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD1RG_0LE---_0LF1RE_1LB0LB_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD1LG_0RE---_0RF1LE_1RB0RB_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_15754_06 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD1RG_0LE---_1RD0LF_1LB1LG_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD1LG_0RE---_1LD0RF_1RB1RG_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_15754_07 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD1RG_0LE0LF_1LC0LB_1LB---_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD1LG_0RE0RF_1RC0RB_1RB---_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15754_08 : ~halts (TM_from_str "1RB1LD_0RC1LG_1LB0RD_1LE0LG_0LF---_0LA0LE_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_1RB0LD_1RE0RG_0RF---_0RA0RE_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15754_09 : ~halts (TM_from_str "1RB1LD_0RC1LG_1LB0RD_1LE1RB_0LF---_0LA0LE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_1RB0LD_1RE1LB_0RF---_0RA0RE_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_15754_10 : ~halts (TM_from_str "1RB1LD_0RC1LG_1LD0RD_0LE0RD_0RA0LF_1LG---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_1RD0LD_0RE0LD_0LA0RF_1RG---_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F D [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_15754_11 : ~halts (TM_from_str "1RB1LD_0RC1LG_1LD0RD_0LE1LB_0RA0LF_1LG---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_1RD0LD_0RE1RB_0LA0RF_1RG---_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15754_12 : ~halts (TM_from_str "1RB1LD_0RC1LG_1LD0RF_1LE1LB_0LA0RA_0LA1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_1RD0LF_1RE1RB_0RA0LA_0RA1LB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15754_13 : ~halts (TM_from_str "1RB1LD_0RC1LG_1LD0RF_1LE1LB_0LA1LE_0LA1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_1RD0LF_1RE1RB_0RA1RE_0RA1LB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15754_14 : ~halts (TM_from_str "1RB1LD_0RC1LG_1LD0RF_1LE1LB_0LA1LF_0LA1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_1RD0LF_1RE1RB_0RA1RF_0RA1LB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.
