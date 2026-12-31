(* SBC7_11952.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11952) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010 d1=110 d1a=1 *)
Lemma sbc7_11952_00 : ~halts (TM_from_str "1RB1RF_0RC0LG_1RD1LG_1LE0RA_---0LF_1RA0RD_1LC1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11952_01 : ~halts (TM_from_str "1RB1RF_0RC0LG_1RD1RA_1LE0RD_0RB0LF_1LG---_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11952_02 : ~halts (TM_from_str "1RB1RF_0RC0RA_0LD---_1LE0LB_1RB1LD_0LD0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11952_03 : ~halts (TM_from_str "1RB1RF_0RC0RA_0LD---_1LE0LB_1RG1LF_0LD0RE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11952_04 : ~halts (TM_from_str "1RB1RF_0RC0RA_0LD---_1LE0LB_1RG1LF_0LD0RE_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11952_05 : ~halts (TM_from_str "1RB1RF_0RC0RA_0LD---_1LE0LD_1RG1LF_0LD0RE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11952_06 : ~halts (TM_from_str "1RB1RF_0RC0RA_0LD---_1LE0LD_1RG1LF_0LD0RE_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_11952_07 : ~halts (TM_from_str "1RB1RF_0RC0RA_0LD0LG_1LE0LB_0RF1LC_0LF1LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LA_0RD0RG_1RE0RB_0LF1RC_0RF1RA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11952_08 : ~halts (TM_from_str "1RB1RF_0RC0RA_0LD0RG_0RE0LF_1RC0LE_1LE1LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11952_09 : ~halts (TM_from_str "1RB1RF_0RC0RA_0LD0RG_0RE0LF_1RC0LE_1LE1RF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11952_10 : ~halts (TM_from_str "1RB1RF_0RC0RA_0LD0RG_1LE0LF_1RC0LE_1LE0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11952_11 : ~halts (TM_from_str "1RB1RF_0RC0RA_0LD0RG_1LE0LF_1RC0LE_1LE1LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11952_12 : ~halts (TM_from_str "1RB1RF_0RC0RA_0LD0RG_1LE0LF_1RC0LE_1LE1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11952_13 : ~halts (TM_from_str "1RB1RF_0RC0RA_0LD0RG_1LE0LF_1RC0LE_1LE1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11952_14 : ~halts (TM_from_str "1RB1RF_0RC0RA_0LD0RG_1LE0LF_1RC0LE_1LE1RF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
