(* SBC7_6339.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6339) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_6339_00 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LE0LD_0LB1LC_1RE1RA_0LE---_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_6339_01 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LE0LD_0LB1LC_1RE1RA_0LE---_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6339_02 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LE0LD_0LE---_0RF0LB_1LE1LA_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_1RE0RD_0RE---_0LF0RB_1RE1RA_1LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000001 d1=010101 d1a=0101 *)
Lemma sbc7_6339_03 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LE0LD_1LC---_0LF0LG_1RG0LF_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;0;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000001 d1=010101 d1a=0101 *)
Lemma sbc7_6339_04 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LE0LD_1LC---_0LF1RB_1RG0LF_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;0;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110 d1=100 d1a=- *)
Lemma sbc7_6339_05 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LE0RD_---0LC_0RF1LB_1LA1RG_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_6339_06 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LF1LD_0RE0RC_---0LB_1RG1RD_0RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_6339_07 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LF1LD_0RE0RE_---0LB_1RG1RD_0RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_6339_08 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LF1LD_1RC0RE_---0LB_1RG1RD_0RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_6339_09 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LG1LD_1RE0RF_1RB1RE_---0LB_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6339_10 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_0LE0LB_1LC0LB_0RA---_1RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6339_11 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_0LE0LB_1LC0LE_0RA---_1RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6339_12 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_0LE0LE_1LC0LB_0RA---_1RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6339_13 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_0LE0LE_1LC0LB_0RA---_1RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6339_14 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_0LE0LE_1LC0LE_0RA---_1RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
