(* SBC7_12112.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12112) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010001 d1=010111 d1a=- *)
Lemma sbc7_12112_00 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RE1LD_1LE0RC_0LB0RF_0RA0LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LG_1LE1RD_1RE0LC_0RB0LF_0LA0RD_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12112_01 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RE1LD_1RC0LB_0RA0RE_0RC0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12112_02 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RE1LD_1RC0LB_0RA0RE_0RC0RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12112_03 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RE1LD_1RC0LB_0RA0RE_1LA0RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12112_04 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RE1LD_1RC0LB_0RA0RE_1RC0RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12112_05 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RE1LD_1RC0LB_1RA0RE_0RC0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12112_06 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RE1LD_1RC0LB_1RA0RE_0RC0RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12112_07 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RE1LD_1RC0LB_1RA0RE_1LA0RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_12112_08 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RE1LD_1RC0LB_1RA0RE_1LC0RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12112_09 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RE1LD_1RC0LB_1RA0RE_1RC0RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1101 *)
Lemma sbc7_12112_10 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RF0LD_0RE1LD_1RA0LB_1LC0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1101 *)
Lemma sbc7_12112_11 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RF0LD_0RE1LD_1RA0LF_1LC0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12112_12 : ~halts (TM_from_str "1RB1RF_1RC---_0LD0LD_0LE1LD_1RE1RF_1RC0RG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12112_13 : ~halts (TM_from_str "1RB1RF_1RC---_0LD0RE_0LE1LD_1RE1RF_0RG0RC_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12112_14 : ~halts (TM_from_str "1RB1RF_1RC---_0LD0RE_1RE1LC_0RF1LD_0LC1RG_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
