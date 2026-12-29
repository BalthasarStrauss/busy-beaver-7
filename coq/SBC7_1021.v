(* SBC7_1021.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1021) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1021_00 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RA_1RE0LF_1RF0RG_1LD1LC_1RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1021_01 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RA_1RE1RG_0LB1LF_0LD0RC_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_1021_02 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RC_1LA0RG_0LB0LF_1LE0LD_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_1021_03 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RC_1LA0RG_0LB0LF_1LE0LD_1RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_1021_04 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RC_1LA0RG_0LB0LF_1RE0LD_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_1021_05 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RC_1LA0RG_0LB0LF_1RE0LD_1RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1021_06 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1LB_0LE1RF_0LB0RC_0RG0RA_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1021_07 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1LD_1RE0RG_0LB1RF_0RA0LB_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1021_08 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1LD_1RE0RG_0LB1RF_1RA0LB_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1021_09 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1LE_0LE1RG_0LB1LF_0RD0RC_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1021_10 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1LF_1LA1RC_0LG0RC_0LB0RE_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_0LD1RF_1RA1LC_0RG0LC_0RB0LE_1RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1021_11 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1LF_1LE0LF_0LB1RF_0RA0RG_0LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1021_12 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1LF_1RE0LF_0LB1RF_0RA0RG_0LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1021_13 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1LF_1RE1RB_0LB1RF_1RA0RG_0LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1021_14 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1LG_1RE1RB_0LB1RF_0RA0LB_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
