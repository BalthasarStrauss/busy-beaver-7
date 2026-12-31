(* SBC7_13330.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13330) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13330_00 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LA0LD_0LE---_0RF0LC_0RG1RG_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RA0RD_0RE---_0LF0RC_0LG1LG_1RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13330_01 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LA0LD_0LE---_1RF0LB_1LE1LA_0RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RA0RD_0RE---_1LF0RB_1RE1RA_0LF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13330_02 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LA1LD_1RE---_1RB1LF_0LC1LA_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RA1RD_1LE---_1LB1RF_0RC1RA_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13330_03 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LA1RD_1RG0LE_0RD0LF_1LA---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RA1LD_1LG0RE_0LD0RF_1RA---_1RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13330_04 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE0LD_1LC1RF_1RD---_0LG1RA_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13330_05 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RA0LD_0LE1RB_1LF---_1RF1RC_0RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13330_06 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE0LD_1LE---_0LF1RG_0RA0RD_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13330_07 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE1LD_0RA0LD_0LB0RF_0LD---_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13330_08 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE1LD_0RA0LD_1LD0RF_1RB---_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13330_09 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE1LD_0RA1RB_0LB0RF_0LD---_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13330_10 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE1LD_0RA1RB_0LB0RF_0LD---_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13330_11 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE1LD_0RA1RB_0LB0RF_0LD---_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13330_12 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE1LD_0RA1RB_0LB0RF_0LD---_0RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13330_13 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE1LD_0RA1RB_0LB0RF_1RB---_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13330_14 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE1LD_0RA1RB_0LB0RF_1RB---_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
