(* SBC7_12592.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12592) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12592_00 : ~halts (TM_from_str "1RB0LC_0LA---_0RD1LG_1LE1RF_0LF0RC_1RC0RB_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12592_01 : ~halts (TM_from_str "1RB0LC_0LA0RG_0RD1LE_1LE1RF_0LF0RB_1RC0RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12592_02 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LC_1LE1RF_0LA0RG_0RE1LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12592_03 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RF_0LA1RG_1RB0RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_12592_04 : ~halts (TM_from_str "1RB0LC_0LC0RA_1LF0RD_1RE0LG_0RB---_0LD1LC_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LA_1RF0LD_1LE0RG_0LB---_0RD1RC_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12592_05 : ~halts (TM_from_str "1RB0LC_0LC0RD_0LF0RD_1RE1LB_1LF0RD_1RB0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LD_0RF0LD_1LE1RB_1RF0LD_1LB0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12592_06 : ~halts (TM_from_str "1RB0LC_0LC0RE_0LA1LD_1RB0LF_0RF---_1LE0RG_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LE_0RA1RD_1LB0RF_0LF---_1RE0LG_1RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C F [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12592_07 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LA0RD_1LB1RF_1LD0RF_---1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12592_08 : ~halts (TM_from_str "1RB0LC_0RC---_1LD1LE_1RA0RG_1LF0LF_1RG0RC_1LF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_12592_09 : ~halts (TM_from_str "1RB0LC_0RC0RF_0RD1RG_1LE1RA_1LF0LG_0RE0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12592_10 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD0RA_0LE0RC_0LF1LE_1RC1RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_12592_11 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD0RG_0LE---_0RA0LF_1LE0RD_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110101 d1=110110 d1a=1 *)
Lemma sbc7_12592_12 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0LB_1LA0RD_0RG0RF_1RE1RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [1] [1;0;1] [1] [1;1;0;1;0;1] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12592_13 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1LG_1RE1RC_0RF1RF_1RA0RE_1LF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12592_14 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RB_1RE1RA_1RG0RF_0LD1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
