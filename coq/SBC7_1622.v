(* SBC7_1622.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1622) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1622_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RE1RD_---1LA_1RF0LD_1LF0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1622_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RG0LD_1LA0LD_1RF---_0RC0RC_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_1622_02 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RG0LD_1LA0LD_1RF---_1LA0RC_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1622_03 : ~halts (TM_from_str "1RB0LB_1LC0RF_---0LD_1LE0RA_1LA0LG_1RB1LA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_---0RD_1RE0LA_1RA0RG_1LB1RA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1622_04 : ~halts (TM_from_str "1RB0LB_1LC0RF_---0LD_1LE0RA_1LA0LG_1RB1LF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_---0RD_1RE0LA_1RA0RG_1LB1RF_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1622_05 : ~halts (TM_from_str "1RB0LB_1LC0RF_---0LD_1LE0RA_1LF0LG_1RB1LA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_---0RD_1RE0LA_1RF0RG_1LB1RA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1622_06 : ~halts (TM_from_str "1RB0LB_1LC0RF_---0LD_1LE0RF_1LA0LG_1RB1LA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_---0RD_1RE0LF_1RA0RG_1LB1RA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1622_07 : ~halts (TM_from_str "1RB0LB_1LC0RF_---0LD_1LE0RF_1LA0LG_1RB1LF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_---0RD_1RE0LF_1RA0RG_1LB1RF_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1622_08 : ~halts (TM_from_str "1RB0LB_1LC0RF_---0LD_1LE0RF_1LF0LG_1RB1LA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_---0RD_1RE0LF_1RF0RG_1LB1RA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1622_09 : ~halts (TM_from_str "1RB0LB_1LC0RF_---0LD_1LE1LE_1LA0LG_1RB1LA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_---0RD_1RE1RE_1RA0RG_1LB1RA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1622_10 : ~halts (TM_from_str "1RB0LB_1LC0RF_---0LD_1LE1LE_1LA0LG_1RB1LF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_---0RD_1RE1RE_1RA0RG_1LB1RF_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1622_11 : ~halts (TM_from_str "1RB0LB_1LC0RF_---1LD_1LE1RG_1RF1LE_0RD1RB_0LE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111111 d1a=11111 *)
Lemma sbc7_1622_12 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LA0LD_1RD1RE_0RB1RG_0LE1RE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111111 d1a=11111 *)
Lemma sbc7_1622_13 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LA0LD_1RD1RE_0RB1RG_0LE1RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111111 d1a=11111 *)
Lemma sbc7_1622_14 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LA0LD_1RD1RE_0RB1RG_1LC1RE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1;1] [0;0;1;1] 15000%N. Qed.
