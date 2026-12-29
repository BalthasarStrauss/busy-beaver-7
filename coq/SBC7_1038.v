(* SBC7_1038.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1038) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=000000 d1=000010 d1a=1 *)
Lemma sbc7_1038_00 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0LE_1LC0RF_1LD0LC_1LA0RC_1RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_1LD0RE_1RC0LF_1RD0RC_1RA0LC_1LA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat G C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0;0;0] [0;0;0;0;1;0] [1;1;1;1;1;1] [1] [0;0;0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000010 d1=001010 d1a=001 *)
Lemma sbc7_1038_01 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0RA_1LE1LB_1RE0LF_1LB0LE_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_1LD0LA_1RE1RB_1LE0RF_1RB0RE_0RF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;0;1;0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101101 d1=111101 d1a=- *)
Lemma sbc7_1038_02 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0RC_1RE0LF_1LD0RA_0LG0LB_1LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1038_03 : ~halts (TM_from_str "1RB---_1RC1LG_1RD1LE_1LC1RD_1LF0LC_1LA0RG_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_1LD1RE_1RC1LD_1RF0RC_1RA0LG_0RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1038_04 : ~halts (TM_from_str "1RB---_1RC1LG_1RD1LE_1LC1RD_1LF0LC_1LA0RG_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_1LD1RE_1RC1LD_1RF0RC_1RA0LG_1RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1038_05 : ~halts (TM_from_str "1RB---_1RC1LG_1RD1LF_0RE0LC_1LF1RA_0LC1RD_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1038_06 : ~halts (TM_from_str "1RB---_1RC1LG_1RD1LF_0RE0LD_1LF1RA_0LC1RD_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1038_07 : ~halts (TM_from_str "1RB---_1RC1LG_1RD1LF_0RE0LG_1LF1RA_0LC0RD_1LF0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1038_08 : ~halts (TM_from_str "1RB---_1RC1LG_1RD1LF_0RE0LG_1LF1RA_0LC0RD_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1038_09 : ~halts (TM_from_str "1RB---_1RC1LG_1RD1RA_1RE0RF_1LD0RC_0RE1LA_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1038_10 : ~halts (TM_from_str "1RB---_1RC1LG_1RD1RF_1LE0RC_1LB0LD_0LE0RD_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1038_11 : ~halts (TM_from_str "1RB---_1RC1LG_1RD1RF_1LE0RC_1LB0LD_1LE0RD_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1038_12 : ~halts (TM_from_str "1RB---_1RC1LG_1RD1RF_1LE0RC_1LB0LF_1LE0RD_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1038_13 : ~halts (TM_from_str "1RB---_1RC1LG_1RD1RF_1LE0RC_1RB0LF_1LE0RD_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1038_14 : ~halts (TM_from_str "1RB---_1RC1RA_0LD0RE_1RE1LC_0RF0LB_1LC1RG_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
