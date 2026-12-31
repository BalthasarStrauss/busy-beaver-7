(* SBC7_12139.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12139) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12139_00 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LD_0LE1LD_1RE1RB_0RG0LB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12139_01 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LD_0LE1LD_1RE1RB_0RG0LB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12139_02 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LD_0LE1LD_1RE1RB_0RG0LB_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12139_03 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LD_0LE1LD_1RE1RB_0RG0LB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12139_04 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LD_0LE1LD_1RE1RB_0RG0LB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12139_05 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LD_0LE1LD_1RE1RB_1RG0LB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_12139_06 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LE_1RA0LE_1LC1LC_0RG1LG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_12139_07 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LE_1RA0LE_1RE1LC_0RG1LG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;1;1;0;1] [0;1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_12139_08 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LE_1RF0LE_1LC1LC_0RG0RB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_12139_09 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LE_1RF1RE_1LC1LC_0RG0RB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_12139_10 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LE_1RF1RE_1RE1LC_0RG0RB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=101101 d1a=1 *)
Lemma sbc7_12139_11 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0RG_0LA0LE_1RA1LF_0RG---_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_12139_12 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LF_1RB0LE_1LF1LF_1LC0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RF_1LB0RE_1RF1RF_1RC0RG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111110 d1=111111 d1a=1 *)
Lemma sbc7_12139_13 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LF_1RB0LE_1LF1LF_1LC0LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RF_1LB0RE_1RF1RF_1RC0RG_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111110 d1=111111 d1a=1 *)
Lemma sbc7_12139_14 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LF_1RB0LE_1LG1LF_1LC0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RF_1LB0RE_1RG1RF_1RC0RB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.
