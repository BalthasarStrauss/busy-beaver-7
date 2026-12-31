(* SBC7_12621.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12621) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_12621_00 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RE_0LA0LB_0LA1RB_---0LG_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LE_0RA0RB_0RA1LB_---0RG_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12621_01 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD1LE_0LA1RG_0RB0LD_0RG0LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD1RE_0RA1LG_0LB0RD_0LG0RE_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12621_02 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD0RE_0LA0RF_0LA1RB_0LB1LF_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD0LE_0RA0LF_0RA1LB_0RB1RF_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12621_03 : ~halts (TM_from_str "1RB1LC_0RC1RB_0LD1RG_0RE0LF_1LF0RC_0LA---_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LB_0RD1LG_0LE0RF_1RF0LC_0RA---_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12621_04 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD---_1LA1RG_0RA0LF_0LG0RA_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD---_1RA1LG_0LA0RF_0RG0LA_0LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12621_05 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LE_0LA0LG_0RF0LD_0RD1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RE_0RA0RG_0LF0RD_0LD1LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12621_06 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RE_0LA---_0RF0RD_1LF0LG_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0LE_0RA---_0LF0LD_1RF0RG_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G B [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12621_07 : ~halts (TM_from_str "1RB1LC_1LA0LE_1RD1LF_0RF0LB_0LC---_1LG0RG_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RE_1LD1RF_0LF0RB_0RC---_1RG0LG_0RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12621_08 : ~halts (TM_from_str "1RB1LC_1LA0LF_1LD0LA_1LE0RB_1RD0LG_0RE1RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RF_1RD0RA_1RE0LB_1LD0RG_0LE1LA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12621_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_0LB0LF_1RB1LA_1RG0LG_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_0RB0RF_1LB1RA_1LG0RG_0RG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12621_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_0LB0LF_1RB1LE_1LG0LG_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_0RB0RF_1LB1RE_1RG0RG_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12621_11 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1RG_1RE0RA_0RF1RB_1RA---_0LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E B [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12621_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD1LC_0RA1LB_---1RF_0RG0LD_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12621_13 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD0RG_1LB0RE_0RF0LE_0LD1RC_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12621_14 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD0RF_1LA0LB_1LG1RC_0RE1LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_0RD0LF_1RA0RB_1RG1LC_0LE1RF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
