(* SBC7_18797.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18797) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18797_00 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD1RF_0LF1LE_1RA0LC_0RB0RA_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_18797_01 : ~halts (TM_from_str "1RB0LG_1RC0RE_0LD0RG_0LE1LD_1RF1LE_0RA0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18797_02 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0RA_0LE0LD_0RF1RG_1LB0RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18797_03 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0RA_1RC1RE_0RC1LF_---0LG_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18797_04 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0RA_1RC1RE_0RC1LF_---0LG_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_18797_05 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD0RA_0LE---_1LB1RE_0LC1LG_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_0LD0LA_0RE---_1RB1LE_0RC1RG_0RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C G [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_18797_06 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD0RA_0LE1RE_1LB---_0LC1LG_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_0LD0LA_0RE1LE_1RB---_0RC1RG_0RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C G [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18797_07 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD0RB_1RE1RF_1RF---_0LA1RC_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18797_08 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD---_0RF1RE_1LA1LE_0RC1RB_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD---_0LF1LE_1RA1RE_0LC1LB_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0010 d1a=- *)
Lemma sbc7_18797_09 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RA_0LB0LE_1RA0LC_0LB0RE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [0] [1] [0;0;1;1] [0;0;1;0] [0;0;1;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18797_10 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_0LG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18797_11 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18797_12 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18797_13 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_1LG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18797_14 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC1RA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
