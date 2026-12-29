(* SBC7_282.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 282) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_282_00 : ~halts (TM_from_str "1RB---_0LC1RF_1RD1LB_0RE1RC_1RA1RF_0RG0LC_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_282_01 : ~halts (TM_from_str "1RB---_0LC1RF_1RD1LD_0LE0LF_1LB0RA_0RG0RE_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_282_02 : ~halts (TM_from_str "1RB---_0LC1RF_1RD1LD_0LE0LF_1LB0RA_0RG0RE_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_282_03 : ~halts (TM_from_str "1RB---_0LC1RF_1RD1LD_0LE1LF_1LB0RA_0RG0RE_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_282_04 : ~halts (TM_from_str "1RB---_0LC1RF_1RD1LD_0LE1LF_1LB0RA_0RG0RE_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_282_05 : ~halts (TM_from_str "1RB---_0LC1RF_1RE0LD_1LB0RD_1RF0LD_0RG1RA_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_282_06 : ~halts (TM_from_str "1RB---_0LC1RF_1RE0LD_1LB0RD_1RF0LG_0RG1RA_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_282_07 : ~halts (TM_from_str "1RB---_0LC1RF_1RE0LD_1LB0RG_1RF0LD_0RG1RA_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_282_08 : ~halts (TM_from_str "1RB---_0LC1RF_1RE0LD_1LC0RF_1LA1LE_1RD1RG_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_282_09 : ~halts (TM_from_str "1RB---_0LC1RF_1RE0LD_1LC0RF_1LA1LE_1RD1RG_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_282_10 : ~halts (TM_from_str "1RB---_0LC1RF_1RE0LD_1LC0RG_1LA1LE_1RG1RD_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_282_11 : ~halts (TM_from_str "1RB---_0LC1RF_1RE1LD_0LE0LC_1LC0RA_1LG0RC_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_1LE1RD_0RE0RC_1RC0LA_1RG0LC_1RC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_282_12 : ~halts (TM_from_str "1RB---_0LC1RF_1RE1LD_0LE0LC_1LC0RA_1RG0RC_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_1LE1RD_0RE0RC_1RC0LA_1LG0LC_1RC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_282_13 : ~halts (TM_from_str "1RB---_0LC1RF_1RE1LD_0LE0LC_1LC0RA_1RG0RC_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_1LE1RD_0RE0RC_1RC0LA_1LG0LC_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_282_14 : ~halts (TM_from_str "1RB---_0LC1RF_1RF0LD_1LE0RC_1LC0LB_0RG0RD_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_1LF0RD_1RE0LC_1RC0RB_0LG0LD_1LE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
