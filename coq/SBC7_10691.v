(* SBC7_10691.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10691) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10691_00 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LG0LD_1RE0LC_1RF---_1RA1LF_1RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_10691_01 : ~halts (TM_from_str "1RB1RB_1LC0RG_0RD0LC_1LE1RF_1LB---_1RA1RG_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_10691_02 : ~halts (TM_from_str "1RB1RB_1LC0RG_0RD0LC_1LE1RF_1LB---_1RA1RG_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10691_03 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LC0LD_1RE0LC_1RF---_1RA1LF_1RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10691_04 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LD0LC_1RE0LA_---0RF_1RA0RE_1RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10691_05 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LD1RC_0RA1LE_1LF0LF_1LB1LE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RD1LC_0LA1RE_1RF0RF_1RB1RE_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10691_06 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LD1RC_0RA1LE_1LF0LF_1LB1LE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RD1LC_0LA1RE_1RF0RF_1RB1RE_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10691_07 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LD1RC_1LE1RD_1RF0LD_---0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10691_08 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LB---_1RF1LE_1RD1RG_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10691_09 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LB0RF_1RF1LE_0RG1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10691_10 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LB0RF_1RF1LE_1LC1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10691_11 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LB0RF_1RF1LE_1LF1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10691_12 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LB0RF_1RF1LE_1RD1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10691_13 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LB0RF_1RF1LE_1RG1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10691_14 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RA_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LA_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
