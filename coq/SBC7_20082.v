(* SBC7_20082.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20082) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20082_00 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RF0LD_0LE---_1RC1LB_1LD0RG_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0LF0RD_0RE---_1LC1RB_1RD0LG_0RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_20082_01 : ~halts (TM_from_str "1RB1RC_0LC0RA_1RG1LD_0LE1RE_0RF0RD_1LB---_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [0] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_20082_02 : ~halts (TM_from_str "1RB1RC_0LC0RD_1LE1LD_0LE1RF_1RC1LB_---0RG_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LD_1RE1RD_0RE1LF_1LC1RB_---0LG_0LA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20082_03 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RE1LD_0LB0LE_0LF---_0RG1RF_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=010110 d1a=11 *)
Lemma sbc7_20082_04 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RE1LD_0LB0LF_1LF---_0RA1RG_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [1;0;0] [0] [0;1;1;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20082_05 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RE1LD_0LB1LB_0RF---_0RA0RG_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20082_06 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RE1LD_0LB1LC_0RF0LE_0RA0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20082_07 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RF0LD_0RE0LD_1LB---_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20082_08 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RF0LD_0RE0LD_1LB---_0RA1LG_0RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20082_09 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RF0LD_0RE0LF_1LB---_0RA0LG_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20082_10 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RF0LD_0RE0LF_1LB---_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20082_11 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RF0LD_0RE0LF_1LB---_0RA1LG_0RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20082_12 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RF0LD_0RE0LG_1LB---_0LG0RG_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20082_13 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RF0LD_0RE0LG_1LB---_0RA0RF_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20082_14 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RF0LD_0RE0LG_1LB---_0RA0RF_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
