(* SBC7_13634.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13634) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13634_00 : ~halts (TM_from_str "1RB0LD_0LC1RG_1LA0RD_1LE0RG_0LF0RB_0RB---_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13634_01 : ~halts (TM_from_str "1RB0LD_0LC1RG_1LA0RD_1LE0RG_0LF0RB_0RB---_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13634_02 : ~halts (TM_from_str "1RB0LD_0LC1RG_1LA0RD_1LE0RG_0LF0RB_0RB---_0RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13634_03 : ~halts (TM_from_str "1RB0LD_0LC1RG_1LF0RD_0RE1LB_1LB1RA_0RE1LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13634_04 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RE0LD_1LC1RD_---1RF_1RG0RB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13634_05 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RE1RD_0RB1LF_1LC---_0LA0RD_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13634_06 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RF1LD_1LE0RB_0LC0LF_0RD---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LG_1LF1RD_1RE0LB_0RC0RF_0LD---_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13634_07 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RF1LD_1LE0RB_0LC0LF_0RD---_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LG_1LF1RD_1RE0LB_0RC0RF_0LD---_0LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13634_08 : ~halts (TM_from_str "1RB0LD_0RC---_0LC1RD_0RE0LB_1LF1RG_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13634_09 : ~halts (TM_from_str "1RB0LD_0RC---_0LC1RD_0RE0LC_1LF1RG_0LA0RB_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13634_10 : ~halts (TM_from_str "1RB0LD_0RC---_0LC1RD_0RE0LD_1LF1RG_0LA0RB_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13634_11 : ~halts (TM_from_str "1RB0LD_0RC---_0LC1RD_0RE0LD_1LF1RG_0LA0RB_0RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13634_12 : ~halts (TM_from_str "1RB0LD_0RC---_0LC1RD_0RE0RB_1LF1RG_0LA0RB_0RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13634_13 : ~halts (TM_from_str "1RB0LD_0RC---_0LC1RD_0RE0RC_1LF1RG_0LA0RB_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13634_14 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RC_1RE1LG_1RF0LC_1LA1LC_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD0LC_1LE1RG_1LF0RC_1RA1RC_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
