(* SBC7_992.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 992) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_992_00 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1LC_0LC0RE_1LF1RB_0RG0LE_0LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=111001 d1=111111 d1a=11111 *)
Lemma sbc7_992_01 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1RA_1LE1RD_1RC0LF_0RG0LD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F A F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=111001 d1=111111 d1a=11111 *)
Lemma sbc7_992_02 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1RA_1LE1RD_1RC0LF_0RG0LD_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F A F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_992_03 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1RD_0RE0RA_1LF0RC_0LG0LE_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_992_04 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1RD_1RE0LG_1LF0RA_0RE0LG_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_992_05 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1RD_1RE0LG_1LF0RA_0RE1LC_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_992_06 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1RE_0LC0RA_0LE1LF_0RD0LG_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_992_07 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1RF_0RE0RA_1LF0RC_0LG0LE_1RC1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_992_08 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1RG_0LD0LE_1LF1RE_0LG0LE_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_992_09 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1RG_1LE0LD_1RF1LD_1LC0RC_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_992_10 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0LG_0LE1LD_1RF0LB_0RB0RA_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0RD0RG_0RE1RD_1LF0RB_0LB0LA_1LF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_992_11 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0RB_1LE1LE_1RB0LF_1LD1LA_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_992_12 : ~halts (TM_from_str "1RB---_1RC0RG_0LD1LD_1RA1LE_1RF0LE_0LD0RA_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_992_13 : ~halts (TM_from_str "1RB---_1RC0RG_0LD1LD_1RA1LE_1RF0LE_0LD0RA_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_992_14 : ~halts (TM_from_str "1RB---_1RC0RG_0LD1LD_1RA1LE_1RF0LE_0LD0RA_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
