(* SBC7_15109.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15109) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_15109_00 : ~halts (TM_from_str "1RB0RG_0LC1RA_1LD1RD_0LE---_1RA0RF_1LB1RB_1LG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_15109_01 : ~halts (TM_from_str "1RB0RG_0LC1RA_1LE0RD_1LB1RB_0LF---_1RA0RD_1LG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15109_02 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RD1LC_---1LE_0RA0LF_1RA0LA_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15109_03 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RF0LD_0RE0LB_1LB1RE_0RE---_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_15109_04 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RF0LD_0RE1LB_1LB1RC_0RE0RB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_15109_05 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RF0LD_0RE1LB_1LB1RC_0RE0RB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D C B [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_15109_06 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RF0LD_0RE1LB_1LB1RC_0RE0RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D C B [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15109_07 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RF0LD_0RE1LB_1LB1RC_0RE1RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15109_08 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RF0LD_0RE1LB_1LB1RC_0RE1RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D C B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15109_09 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RF0LD_0RE1LB_1LB1RC_0RE1RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15109_10 : ~halts (TM_from_str "1RB0RG_0LC1RB_---1LD_1RE0LF_1RA0RE_0LA0RD_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LB_---1RD_1LE0RF_1LA0LE_0RA0LD_1RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15109_11 : ~halts (TM_from_str "1RB0RG_0LC1RB_---1LD_1RE0LF_1RA0RE_0LA0RD_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LB_---1RD_1LE0RF_1LA0LE_0RA0LD_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15109_12 : ~halts (TM_from_str "1RB0RG_0LC1RB_1RA1LD_1RE0LF_---0RC_0LA0RD_1LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LB_1LA1RD_1LE0RF_---0LC_0RA0LD_1RF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15109_13 : ~halts (TM_from_str "1RB0RG_0LC1RB_1RD0LD_0RE1LF_1LB1RC_0RB0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_15109_14 : ~halts (TM_from_str "1RB0RG_0LC1RB_1RF1LD_0LE0RF_0LC1LB_0RA0RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LB_1LF1RD_0RE0LF_0RC1RB_0LA0LB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.
