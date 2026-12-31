(* SBC7_17713.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17713) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17713_00 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0LD_1LC---_0LF0LG_1RE0RA_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE0RD_1RC---_0RF0RG_1LE0LA_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17713_01 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0LD_1LC---_0LF0LG_1RE0RA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE0RD_1RC---_0RF0RG_1LE0LA_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17713_02 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE1RD_0RB0LA_0RF1LB_1RA---_1LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE1LD_0LB0RA_0LF1RB_1LA---_1RF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011010 d1=001010 d1a=- *)
Lemma sbc7_17713_03 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LD0RD_0RF0LE_1LB---_1RG1RA_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0RD0LD_0LF0RE_1RB---_1LG1LA_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E B [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;0;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17713_04 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LD1LA_1RE0LG_---0RF_0RB0RD_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1RD1RA_1LE0RG_---0LF_0LB0LD_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17713_05 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LE1RD_0LE0RB_1RG1LF_0LE0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1RE1LD_0RE0LB_1LG1RF_0RE0RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17713_06 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LF0RD_0LA1RE_1LA0LG_1LE0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1RF0LD_0RA1LE_1RA0RG_1RE0RD_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17713_07 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LE0RA_1RA1LF_1LD1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RE0LA_1LA1RF_1RD1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17713_08 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LE1LF_1RC1LB_0LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RE1RF_1LC1RB_0RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17713_09 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LE1RE_1RC1LF_---1LG_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RE1LE_1LC1RF_---1RG_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17713_10 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_1RE1LF_0LB1LA_0LA0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_1LE1RF_0RB1RA_0RA0RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17713_11 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LG1RD_0RB1LE_0LA0LF_1RD---_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_0RG1LD_0LB1RE_0RA0RF_1LD---_0LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17713_12 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RD1LD_0LE1LF_0RA1LD_0LA0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0LD1RD_0RE1RF_0LA1RD_0RA0RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17713_13 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LG0LD_1LE1LF_1RB0LG_---0LA_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_1RG0RD_1RE1RF_1LB0RG_---0RA_0LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17713_14 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LG0RD_0LA0LE_1RF---_0RB1LD_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RG0LD_0RA0RE_1LF---_0LB1RD_1LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
