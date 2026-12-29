(* SBC7_1020.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1020) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1020_00 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0LG_1LE1RF_0LB1LE_0RG0RA_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1020_01 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0LG_1RE1RB_0LB1RF_1RA0LB_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1020_02 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0LG_1RE1RF_0LB1LE_0RG0RA_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000010 d1=001010 d1a=001 *)
Lemma sbc7_1020_03 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RA_1LE1LD_0LF0RE_1LB0LG_1RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_0LD0LA_1RE1RD_0RF0LE_1RB0RG_1LG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;0;1;0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1020_04 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RA_1LE1RF_0LB0LC_0RG1RC_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1020_05 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RA_1LE1RF_0LB0LE_0RG0LB_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1020_06 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RA_1LE1RF_0LB0LE_0RG1RG_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1020_07 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RA_1LE1RG_0LB0RF_0RD0LD_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1020_08 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RA_1LE1RG_0LB1LF_0LD0RC_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1020_09 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RA_1LE1RG_0RE1LF_0LB0RC_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1020_10 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RA_1RE0LF_0LF0RG_1LG1LC_1RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1020_11 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RA_1RE0LF_1RF0RB_1LD1LG_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1020_12 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RA_1RE0LF_1RF0RG_1LD0LF_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1020_13 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RA_1RE0LF_1RF0RG_1LD0LF_1RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1020_14 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RA_1RE0LF_1RF0RG_1LD1LC_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.
