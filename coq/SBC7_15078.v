(* SBC7_15078.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15078) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15078_00 : ~halts (TM_from_str "1RB0RF_1RC0RF_1LD0LF_1RB1LE_0LC0LD_1LG1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LF_1RD0RF_1LB1RE_0RC0RD_1RG1LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_15078_01 : ~halts (TM_from_str "1RB0RF_1RC0RF_1LD1LC_0LE0RC_1LF0LB_1LG1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LF_1RD1RC_0RE0LC_1RF0RB_1RG1LB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15078_02 : ~halts (TM_from_str "1RB0RF_1RC0RG_0LC1LD_1RA0LE_0LB0RD_1RB---_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LG_0RC1RD_1LA0RE_0RB0LD_1LB---_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15078_03 : ~halts (TM_from_str "1RB0RF_1RC0RG_0LC1LD_1RA0LE_0LB0RD_1RB---_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LG_0RC1RD_1LA0RE_0RB0LD_1LB---_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15078_04 : ~halts (TM_from_str "1RB0RF_1RC0RG_0LC1LD_1RA0LE_0LB0RD_1RB---_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LG_0RC1RD_1LA0RE_0RB0LD_1LB---_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15078_05 : ~halts (TM_from_str "1RB0RF_1RC0RG_0LC1LD_1RA0LE_0LB0RD_1RB---_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LG_0RC1RD_1LA0RE_0RB0LD_1LB---_1RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15078_06 : ~halts (TM_from_str "1RB0RF_1RC0RG_0LC1RD_1LE0RA_1RF0LE_1LB0RC_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15078_07 : ~halts (TM_from_str "1RB0RF_1RC0RG_0LD---_0LE1LD_1RE1RA_1RD1RG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_15078_08 : ~halts (TM_from_str "1RB0RF_1RC0RG_0LD1RE_1RB1LC_0RA1LE_0RC0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C E F [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15078_09 : ~halts (TM_from_str "1RB0RF_1RC0RG_0RD1LE_0RE---_0LF1RA_1LG0LA_0LC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G G A [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15078_10 : ~halts (TM_from_str "1RB0RF_1RC0RG_0RD1LE_0RE---_0LF1RA_1LG0LG_0LC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G G A [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15078_11 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LC1LD_1RA0LE_0LB0RD_---1RB_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LG_1RC1RD_1LA0RE_0RB0LD_---1LB_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15078_12 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LC1LD_1RA0LE_0LB0RD_---1RB_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LG_1RC1RD_1LA0RE_0RB0LD_---1LB_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=011 d1a=01 *)
Lemma sbc7_15078_13 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD---_1RA0LE_1LD1LF_1RA0LD_1RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD---_1LA0RE_1RD1RF_1LA0RD_1LG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F E [0] [1] [1] [1] [0;0;1] [0;1;1] [1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_15078_14 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0RB_0LA1LE_0LG1LF_0RB---_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD0LB_0RA1RE_0RG1RF_0LB---_0RC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.
