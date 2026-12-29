(* SBC7_7146.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7146) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7146_00 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RA0LD_1RE1LC_1RA---_0RG0RB_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7146_01 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RA1LD_1RE0LB_1RG1LA_0RD0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7146_02 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RA1LD_1RE0LB_1RG1RA_0RD0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7146_03 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RC1RD_1RA0LE_---1LD_1RG0RB_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7146_04 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RE1LD_1RE0LB_1RG1LA_0RD0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7146_05 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RG0LD_1RE0LC_1LA---_1RC0RB_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7146_06 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RG0LD_1RE1LC_1LA1RF_1RC0RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7146_07 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LA0LD_0LE---_1LC0RD_0RG0RB_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7146_08 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LA0LD_0LE---_1RD1LC_0RG0RB_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7146_09 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LD0LD_1RE0RG_1RA---_1RC0RB_0LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7146_10 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LD1RC_1RA0LE_---1LD_1RG0RG_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7146_11 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LE0LD_0LC---_0RA0LG_0LG0RD_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LF_1RE0RD_0RC---_0LA0RG_0RG0LD_1LB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7146_12 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LE0LD_0LC---_1RB0RG_0LE0RD_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LF_1RE0RD_0RC---_1LB0LG_0RE0LD_0LA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7146_13 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LE0LD_0LC---_1RB0RG_0LE1LE_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LF_1RE0RD_0RC---_1LB0LG_0RE1RE_0LA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7146_14 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LE0LD_0RC0LG_1LA1RG_1RC0RB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
