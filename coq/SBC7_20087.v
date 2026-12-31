(* SBC7_20087.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20087) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20087_00 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RD0LD_0RE1LB_1LB1LF_0RA---_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20087_01 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RD0LD_0RE1LB_1LB1LF_0RA---_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20087_02 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RD0LD_0RE1LB_1LB1RF_0LA1RB_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20087_03 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RF0LD_0RE0LD_1LB---_0RA1LB_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20087_04 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RF0LD_0RE0LG_1LB---_0RA0RF_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20087_05 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RF0LD_0RE0LG_1LB---_0RA1LB_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20087_06 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RF0LD_0RE1LB_1LB---_0RA1LB_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20087_07 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RF0RD_0LE0RF_1LB---_0RA1LF_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20087_08 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RF0RD_1LE0RF_1LB1RC_0RE0RA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_20087_09 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RF1LD_1LE0RG_1LC0LB_1LC0RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LG_1LF1RD_1RE0LG_1RC0RB_1RC0LA_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20087_10 : ~halts (TM_from_str "1RB1RC_0LC1LA_1LF0RD_1RE0LC_1RC0RG_0RB0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20087_11 : ~halts (TM_from_str "1RB1RC_0LC1LA_1LF0RD_1RE0LF_1RC0RG_0RB0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20087_12 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RE1LD_0LC1RF_0RA0LG_0RE0LB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20087_13 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RE1LD_0LC1RF_0RA0LG_0RE0LC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20087_14 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RE1LD_0RB1RF_0RA0LG_0RE0LB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
