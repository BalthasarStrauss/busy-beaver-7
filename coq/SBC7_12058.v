(* SBC7_12058.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12058) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_12058_00 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LF1LD_0RE0RE_---0LB_1RG1RD_0RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_12058_01 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LF1LD_1RC0RE_---0LB_1RG1RD_0RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12058_02 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LF1RD_0LF1RE_1LF0RA_1RE0LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_12058_03 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RA0LD_0LE0LD_1LC0RF_0RA---_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12058_04 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RA0LD_0LE1LB_0RB---_1RA0LD_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12058_05 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RA0LD_0LE1LB_0RB---_1RA0LD_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_12058_06 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RA0LD_0LE1LG_1LC---_1RA0RA_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_12058_07 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RA0LD_0LE1LG_1LC0RF_0RA---_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_12058_08 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RA0LD_0LE1LG_1LC0RF_0RA---_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12058_09 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RA0LD_0RE0LE_0LB1LC_1RA---_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12058_10 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RA0LD_0RE0LE_0LB1LC_1RA---_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12058_11 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RA0LD_0RE0LE_0LB1LC_1RA---_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12058_12 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RA0LD_0RE0LE_0LB1LC_1RA---_0RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12058_13 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RA0LD_0RE1LG_0LB---_1RA0LE_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_12058_14 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RA0LD_1LE0LB_0LB0RA_0LE---_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
