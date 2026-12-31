(* SBC7_14974.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14974) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14974_00 : ~halts (TM_from_str "1RB0RF_0LC0RG_0RD1RC_0LE0LB_1LA0RF_0RB1LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14974_01 : ~halts (TM_from_str "1RB0RF_0LC0RG_0RD1RC_0LE0LC_1LA0RF_0RB1LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14974_02 : ~halts (TM_from_str "1RB0RF_0LC0RG_0RD1RC_1LC0LE_1LA0RF_0RB1LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14974_03 : ~halts (TM_from_str "1RB0RF_0LC0RG_0RD1RC_1LE1RA_0LA0RF_0LD0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14974_04 : ~halts (TM_from_str "1RB0RF_0LC0RG_0RD1RC_1LE1RA_0LA0RG_0LD---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14974_05 : ~halts (TM_from_str "1RB0RF_0LC0RG_0RE1RD_1LE---_1LA0RF_0RG0LD_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14974_06 : ~halts (TM_from_str "1RB0RF_0LC0RG_0RE1RD_1LE---_1LA0RF_0RG0LG_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14974_07 : ~halts (TM_from_str "1RB0RF_0LC0RG_0RE1RD_1RE---_1LA0RF_0RG0LG_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14974_08 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LA1RD_1LE0RF_0RC0LF_0RB0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_14974_09 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LE1RD_0RC0RB_0LA0LD_1LB---_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LG_1RE1LD_0LC0LB_0RA0RD_1RB---_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D C E [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_14974_10 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LE1RD_0RC0RB_0LA0LD_1LB---_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LG_1RE1LD_0LC0LB_0RA0RD_1RB---_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D C E [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14974_11 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RD1LC_1RA0RE_1RA1LB_1RE0LA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_14974_12 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RE1LD_1LB1LE_0RA---_1LA1RE_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LG_1LE1RD_1RB1RE_0LA---_1RA1LE_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;0;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14974_13 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RF0LD_0LE---_1RC1LB_1LA1LG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LG_1LF0RD_0RE---_1LC1RB_1RA1RG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14974_14 : ~halts (TM_from_str "1RB0RF_0LC0RG_1RF0RD_0LE0RA_1LB1RC_0RE1LD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
