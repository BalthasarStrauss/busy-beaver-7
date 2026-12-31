(* SBC7_17469.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17469) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17469_00 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LF1LD_0RE---_1RB0LB_0LG0LE_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_1RF1RD_0LE---_1LB0RB_0RG0RE_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;0;1] [1] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17469_01 : ~halts (TM_from_str "1RB0LC_1LC1LE_0LE1RD_1LG0RB_0RD1LF_0LA---_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RE_0RE1LD_1RG0LB_0LD1RF_0RA---_0LC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17469_02 : ~halts (TM_from_str "1RB0LC_1LC1LE_0RA1LD_0LC1LG_---1RF_1RC0LE_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RE_0LA1RD_0RC1RG_---1LF_1LC0RE_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011010 d1=001010 d1a=- *)
Lemma sbc7_17469_03 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LD0RD_0RF0LE_1LB---_1RG1RA_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0RD0LD_0LF0RE_1RB---_1LG1LA_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E B [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;0;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17469_04 : ~halts (TM_from_str "1RB0LC_1LC1RA_0LG1RD_1LF1LE_0LF0RF_0LA0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_0RG1LD_1RF1RE_0RF0LF_0RA0LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G F [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17469_05 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LD1LA_1RE0LG_0RF---_0RB0RD_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_0RD1RA_1LE0RG_0LF---_0LB0LD_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17469_06 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LE1RD_---0RB_0RA1LF_0LG0LA_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_0RE1LD_---0LB_0LA1RF_0RG0RA_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17469_07 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RD1LA_1LE0RG_0RB0LF_0LE0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1LD1RA_1RE0LG_0LB0RF_0RE0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B A C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17469_08 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA0LD_0LE0RA_1RC1LF_0LD1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA0RD_0RE0LA_1LC1RF_0RD1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17469_09 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA0LD_0LE0RB_1LA1LF_0LD1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA0RD_0RE0LB_1RA1RF_0RD1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17469_10 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LC1LE_0LA0LF_1RF1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RC1RE_0RA0RF_1LF1RG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17469_11 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LC1LE_0LA0RF_1RC1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RC1RE_0RA0LF_1LC1RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17469_12 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LC1LE_0LA1LF_0RF0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RC1RE_0RA1RF_0LF0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17469_13 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LC1LE_0LA1LF_1RF0LG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RC1RE_0RA1RF_1LF0RG_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C A [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17469_14 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LC1LE_0LA1RF_1RC1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RC1RE_0RA1LF_1LC1RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.
