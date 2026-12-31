(* SBC7_16215.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16215) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16215_00 : ~halts (TM_from_str "1RB1LE_0RC1LG_0LD1RC_1LA0RF_1LF---_1RG0LB_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_0RD1LC_1RA0LF_1RF---_1LG0RB_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B E [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16215_01 : ~halts (TM_from_str "1RB1LE_0RC1LG_0LD1RG_0RE0LB_0LF---_1LB1RC_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_0RD1LG_0LE0RB_0RF---_1RB1LC_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16215_02 : ~halts (TM_from_str "1RB1LE_0RC1LG_0LD1RG_1LE0LB_0LA1RF_0RB0RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16215_03 : ~halts (TM_from_str "1RB1LE_0RC1LG_0RD0RB_1LE1RA_0LF0RB_0LA0RE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16215_04 : ~halts (TM_from_str "1RB1LE_0RC1LG_0RD0RB_1LE1RA_0LF1LF_0LA0LA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16215_05 : ~halts (TM_from_str "1RB1LE_0RC1LG_0RD1LC_0LE1RG_0LF---_1LB0LB_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_0LD1RC_0RE1LG_0RF---_1RB0RB_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16215_06 : ~halts (TM_from_str "1RB1LE_0RC1LG_0RD1RG_0LE---_0LF---_1LB0LB_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_0LD1LG_0RE---_0RF---_1RB0RB_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16215_07 : ~halts (TM_from_str "1RB1LE_0RC1LG_0RD1RG_0LE---_0LF0LB_1LB1RD_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_0LD1LG_0RE---_0RF0RB_1RB1LD_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16215_08 : ~halts (TM_from_str "1RB1LE_0RC1LG_0RD1RG_1LC0LE_0LF---_1LB0LB_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_0LD1LG_1RC0RE_0RF---_1RB0RB_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16215_09 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0LF_0LA---_0LB0LF_0RA0LD_0RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0RF_0RA---_0RB0RF_0LA0RD_0LF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16215_10 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0LF_0LA---_0LB0LF_0RA0LD_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0RF_0RA---_0RB0RF_0LA0RD_0LF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16215_11 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0LF_0LA0LD_0LB0LF_0RA---_0RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0RF_0RA0RD_0RB0RF_0LA---_0LD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16215_12 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0LF_0LA0RD_0LB0LF_1RC0LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0RF_0RA0LD_0RB0RF_1LC0RA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16215_13 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0LF_0LA0RD_0LB0LF_1RC0LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0RF_0RA0LD_0RB0RF_1LC0RA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16215_14 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0LF_0LA0RD_0LB0RC_1RC0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0RF_0RA0LD_0RB0LC_1LC0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
