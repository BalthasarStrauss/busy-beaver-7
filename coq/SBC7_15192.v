(* SBC7_15192.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15192) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15192_00 : ~halts (TM_from_str "1RB0RG_1LC1LD_0LF0RD_0RA0LE_1LB---_1RD0LA_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RD_0RF0LD_0LA0RE_1RB---_1LD0RA_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15192_01 : ~halts (TM_from_str "1RB0RG_1LC1LD_0RB0LD_1LE1RF_1RF0LF_0LC0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RD_0LB0RD_1RE1LF_1LF0RF_0RC0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15192_02 : ~halts (TM_from_str "1RB0RG_1LC1LD_0RE0LD_1LC1RC_1LF0LE_1RA0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15192_03 : ~halts (TM_from_str "1RB0RG_1LC1LD_1LA0LC_---1RE_1LA0RF_1RA0LB_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15192_04 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RC1RE_0RB0RF_1RA0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15192_05 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RC1RE_0RB0RF_1RA1LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15192_06 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RC1RE_0RB0RF_1RA1LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15192_07 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RC1RE_0RF0RF_1LE1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15192_08 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RC1RE_0RF0RF_1RA0LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15192_09 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RC1RE_0RF0RF_1RA1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15192_10 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RC1RE_0RF0RF_1RA1RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15192_11 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RC1RE_1LA0RF_1RA0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15192_12 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RC1RE_1LG0RF_1RA1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15192_13 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RC1RE_1LG0RF_1RA1RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15192_14 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB0LB_0RF1RE_0RB0RF_1RA0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
