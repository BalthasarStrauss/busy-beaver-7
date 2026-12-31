(* SBC7_20406.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20406) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20406_00 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RA0LD_0LE1LC_1RC1RA_0RE0LE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_20406_01 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RA0LD_0LE1RD_0RC1LC_0RA0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20406_02 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RA0LD_1LE1LC_1RB1RC_0RA0LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20406_03 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RA0LD_1LE1LC_1RB1RC_0RA1LE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20406_04 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RA0LD_1LE1LC_1RB1RF_0RA0LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20406_05 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RA0LD_1LE1LC_1RE1RF_0RA0LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20406_06 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD0LB_1RF1RE_1RD0RA_1LC0RC_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_20406_07 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE1LD_0LB0LE_0RD0RA_0RD0RC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_20406_08 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE1LD_0LB0LE_1LC0RA_0RD0RC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20406_09 : ~halts (TM_from_str "1RB1RG_1LC1RG_0LF1LD_0RE0RE_0RA0LB_1RA0LA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G E [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20406_10 : ~halts (TM_from_str "1RB1RG_1LC1RG_0LF1LD_0RE0RE_0RA0LB_1RA1RD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G E [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20406_11 : ~halts (TM_from_str "1RB1RG_1LC1RG_0LF1LD_0RE0RF_0RF0LF_1RA0LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G F [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_20406_12 : ~halts (TM_from_str "1RB1RG_1LC1RG_1LD1RC_1RA0LE_---1LF_0LC0RA_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_20406_13 : ~halts (TM_from_str "1RB1RG_1LC1RG_1RE0RD_0LC0LD_1LF0RF_0RA0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G F [0] [1] [0;0;1] [1] [1;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_20406_14 : ~halts (TM_from_str "1RB1RG_1LC1RG_1RF0LD_1LE0RC_0LC0LB_0RA0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LG_1LF0RD_1RE0LC_0RC0RB_0LA0RC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
