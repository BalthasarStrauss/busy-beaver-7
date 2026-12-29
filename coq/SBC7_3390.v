(* SBC7_3390.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3390) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=101011 d1=011011 d1a=01 *)
Lemma sbc7_3390_00 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD---_1RE1RG_0LF0LA_1RC1LG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3390_01 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0LE_0LA1RF_1LC1LE_1RB1RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3390_02 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0LE_1RE0RG_1LA1LB_0LB0LA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3390_03 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RA_1LA0LB_1LF0RA_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0LA_1RA0RB_1RF0LA_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3390_04 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RA_1LA0LB_1LF1LB_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0LA_1RA0RB_1RF1RB_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3390_05 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RA_1LA0LB_1LF1LG_0LA0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0LA_1RA0RB_1RF1RG_0RA0RF_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3390_06 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RG_1LA0LB_1LF0RG_0LA0LF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0LG_1RA0RB_1RF0LG_0RA0RF_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3390_07 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RG_1LA0LB_1LF1LB_0LA0LF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0LG_1RA0RB_1RF1RB_0RA0RF_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3390_08 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RG_1LA0RF_1LA0LD_1RC0LD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3390_09 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RG_1LA0RF_1LA0LD_1RC0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3390_10 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RG_1LA0RF_1LA0LE_1RC0LD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3390_11 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RG_1LA0RF_1LA0LE_1RC0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_3390_12 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1LA_1RE0RD_1LC1RG_---0LD_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3390_13 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1RG_1LA0LB_1LF0RA_0LA0LF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD1LG_1RA0RB_1RF0LA_0RA0RF_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_3390_14 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD---_0RE0RA_0LF1LF_1LA0RB_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.
