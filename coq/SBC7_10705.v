(* SBC7_10705.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10705) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10705_00 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD0LE_1LE1RF_0LB---_0RG1LA_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_10705_01 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD0RA_1LE1LA_0LF0LE_0LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RC_0LD0LA_1RE1RA_0RF0RE_0RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10705_02 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD0RA_1LE1RB_0LF0LE_0LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RC_0LD0LA_1RE1LB_0RF0RE_0RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10705_03 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD0RF_1LE1LG_0LB0RF_0LD0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10705_04 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD0RF_1LE1LG_0LB0RG_0LD---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10705_05 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD0RF_1LE1LG_0LB1RD_0LD---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10705_06 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD0RF_1LE1RG_0LB0RC_0LD---_0RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10705_07 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LE_1LE1RB_0LB0RF_0RA1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10705_08 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LE_1LE1RF_0LB0LF_0RA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10705_09 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LE_1LE1RF_0LB0LG_0RA---_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10705_10 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LE_1LE1RF_0LB0LG_0RA---_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10705_11 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LE_1LE1RF_0LB0LG_0RA---_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_10705_12 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LE_1LE1RF_0LB0RG_0RA1RE_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10705_13 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LE_1LE1RF_0LB1LF_0RA0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10705_14 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LE_1LE1RF_0LB1LG_0RA1LG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
