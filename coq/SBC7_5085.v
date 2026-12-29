(* SBC7_5085.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5085) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_5085_00 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0LF_1LE0RF_1LC0LE_1LE1RG_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD0RF_1RE0LF_1RC0RE_1RE1LG_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_5085_01 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0LF_1LE0RF_1LC0LE_1LE1RG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD0RF_1RE0LF_1RC0RE_1RE1LG_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5085_02 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0LF_1RE1RC_1LC0RA_0RG0LG_0LE0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5085_03 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0LF_1RE1RC_1LC0RA_0RG0LG_0LE1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5085_04 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0LF_1RE1RC_1LC0RA_1LC0LG_0LE1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5085_05 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0LF_1RE1RC_1LC0RA_1LC0LG_0LF0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5085_06 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0LF_1RE1RC_1LC0RA_1LC0LG_0LF1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5085_07 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0LF_1RE1RC_1LC0RG_1LC1LE_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5085_08 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0LF_1RE1RC_1LC0RG_1LC1LE_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5085_09 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0LF_1RE1RC_1LC0RG_1LC1LE_1RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5085_10 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0LF_1RE1RC_1LC0RG_1LC1LE_1RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_5085_11 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0RB_1LE1RG_1RA1LF_0LD0LD_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_5085_12 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0RB_1LE1RG_1RA1LF_0LD0LG_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5085_13 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0RC_1LE0RA_1LF0LE_1LG1RE_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD0LC_1RE0LA_1RF0RE_1RG1LE_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_5085_14 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0RC_1LE1RG_1RA1LF_0LD0LD_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.
