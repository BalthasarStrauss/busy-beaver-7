(* SBC7_5070.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5070) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5070_00 : ~halts (TM_from_str "1RB0RB_1RC1RF_0LD---_0LE1LD_1RE1RF_0RG0RA_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5070_01 : ~halts (TM_from_str "1RB0RB_1RC1RF_0LD---_0LE1LD_1RE1RF_1RG0RA_0LF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5070_02 : ~halts (TM_from_str "1RB0RB_1RC1RF_0LD1LA_0LF0LE_0RA1LD_1RA1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5070_03 : ~halts (TM_from_str "1RB0RB_1RC1RF_0LD1LA_0LF0LE_0RG1LD_1RA1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010 d1=110 d1a=- *)
Lemma sbc7_5070_04 : ~halts (TM_from_str "1RB0RB_1RC1RF_0LD1LC_0LA1LE_0LC0LF_1RF0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LF_0RD1RC_0RA1RE_0RC0RF_1LF0LG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [1;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010 d1=110 d1a=- *)
Lemma sbc7_5070_05 : ~halts (TM_from_str "1RB0RB_1RC1RF_0LD1LC_0LA1LE_0LC1LA_1RF0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LF_0RD1RC_0RA1RE_0RC1RA_1LF0LG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [1;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5070_06 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD---_0LE1LD_1RA1RF_0RG0RA_0LC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5070_07 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD---_0LE1LD_1RA1RF_0RG0RA_0LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5070_08 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD---_0LE1LD_1RA1RF_0RG0RA_1LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5070_09 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD---_0LE1LD_1RA1RF_0RG0RA_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5070_10 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD---_0LE1LD_1RA1RF_0RG0RA_1LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5070_11 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD---_0LE1LD_1RA1RF_0RG0RA_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5070_12 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD---_0LE1LD_1RA1RF_0RG0RA_1RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5070_13 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD---_0LE1LD_1RA1RF_1RG0RA_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5070_14 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD---_0LE1LD_1RA1RF_1RG0RA_0LF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
