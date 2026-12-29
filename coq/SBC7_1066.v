(* SBC7_1066.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1066) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_1066_00 : ~halts (TM_from_str "1RB---_1RC1RE_1RD1RA_0LE0LG_1LB1RF_1LD0RB_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1066_01 : ~halts (TM_from_str "1RB---_1RC1RE_1RD1RE_1LE0RG_1RC0LF_1LA1LD_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1066_02 : ~halts (TM_from_str "1RB---_1RC1RE_1RD1RE_1LE0RG_1RC0LF_1LA1LD_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1066_03 : ~halts (TM_from_str "1RB---_1RC1RF_0LC0LD_0LE1LD_1RA1RB_0RE0RG_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1066_04 : ~halts (TM_from_str "1RB---_1RC1RF_0LC0LD_0LE1LD_1RA1RF_1RC0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1066_05 : ~halts (TM_from_str "1RB---_1RC1RF_0LC0LD_1RA1LE_0LD1LE_0RB0RG_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1066_06 : ~halts (TM_from_str "1RB---_1RC1RF_0LC0LD_1RE1LD_1RB1LC_0RB0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1066_07 : ~halts (TM_from_str "1RB---_1RC1RF_0LD---_0LE1LD_1RA0LD_1RG0RG_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1066_08 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0LA_1RF1LE_0LF0RB_0RG0LC_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_0RD0RA_1LF1RE_0RF0LB_0LG0RC_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1066_09 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0LD_0LE1LD_1RA1RB_0LE0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1066_10 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0LD_0LE1LD_1RA1RB_0RC0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1066_11 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0LE_0RA0LE_1LC0RF_1RG0LA_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1066_12 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0LE_0RA0LE_1LC0RF_1RG0LB_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1066_13 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0LE_0RA0LE_1LC0RF_1RG0LC_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_1066_14 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0LE_1RF0LE_1LC0RF_1RG0LA_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
