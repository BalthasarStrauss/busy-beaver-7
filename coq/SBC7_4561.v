(* SBC7_4561.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4561) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4561_00 : ~halts (TM_from_str "1RB0LG_1RC1LE_0RD0LB_1LE1RF_0LB1RC_1RA---_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4561_01 : ~halts (TM_from_str "1RB0LG_1RC1LE_0RD0LC_1LE1RF_0LB1RC_1RA---_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4561_02 : ~halts (TM_from_str "1RB0LG_1RC1LE_0RD0LD_1LE1RF_0LB0RC_1RA---_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4561_03 : ~halts (TM_from_str "1RB0LG_1RC1LE_0RD1LA_1RE1RG_0LB0RF_---0LD_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4561_04 : ~halts (TM_from_str "1RB0LG_1RC1LE_0RD1LA_1RE1RG_0LB1RF_---0LB_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4561_05 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD0RA_1RD0RB_0LF0RD_1LD0LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_4561_06 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD0RF_0RA0LB_1LA1LB_0LD1RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RE_1RD0LF_0LA0RB_1RA1RB_0RD1LB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4561_07 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD1LE_0LE0LB_0LA0RF_---1RB_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RE_1RD1RE_0RE0RB_0RA0LF_---1LB_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4561_08 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD1LE_0LE0LB_0LA0RF_---1RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RE_1RD1RE_0RE0RB_0RA0LF_---1LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4561_09 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD1LE_0LE0LB_0LA0RF_---1RB_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RE_1RD1RE_0RE0RB_0RA0LF_---1LB_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4561_10 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD1LE_0LE0LC_0LA0RF_---1RB_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RE_1RD1RE_0RE0RC_0RA0LF_---1LB_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4561_11 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD1LE_0LE0LC_0LA0RF_---1RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RE_1RD1RE_0RE0RC_0RA0LF_---1LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4561_12 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD1LE_0LE0LC_0LA0RF_---1RB_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RE_1RD1RE_0RE0RC_0RA0LF_---1LB_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4561_13 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD1RC_0LB1RE_0LF0RC_0LA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RE_1RD1LC_0RB1LE_0RF0LC_0RA0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4561_14 : ~halts (TM_from_str "1RB0LG_1RC1LE_1RD0LD_0RE1RF_1LF1RA_0LC---_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
