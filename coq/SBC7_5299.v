(* SBC7_5299.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5299) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5299_00 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA1LD_1RC1RE_1LC0LE_1RG0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5299_01 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA1LD_1RC1RE_1LC0LE_1RG0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5299_02 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA1LD_1RC1RE_1LC0LE_1RG1RC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5299_03 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA1LD_1RC1RE_1LC0LE_1RG1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5299_04 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA1LD_1RE0RC_1LC0LE_1RG1RC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5299_05 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA1LD_1RE1LG_1LC0LE_1RG0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5299_06 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA1LD_1RE1LG_1LC0LE_1RG0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5299_07 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA1LD_1RE1LG_1LC0LE_1RG1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5299_08 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA1LD_1RE1RE_1LC0LE_1RG0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5299_09 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA1LD_1RE1RE_1LC0LE_1RG0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5299_10 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA1LD_1RE1RF_1LC0LE_1RG0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_5299_11 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RD0LD_1LE0RG_0RF1LG_1RG0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_5299_12 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RE0LD_1LB0RC_0LG0RA_---1LD_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LF_1LE0RD_1RB0LC_0RG0LA_---1RD_1LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_5299_13 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RE0LD_1LB0RC_0LG0RA_---1LD_1RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LF_1LE0RD_1RB0LC_0RG0LA_---1RD_1LD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5299_14 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RE0LD_1LC1LB_1RB1RC_1RG0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
