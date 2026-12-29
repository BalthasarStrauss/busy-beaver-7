(* SBC7_944.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 944) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_944_00 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0LB_1RE1LC_0RF0RE_1LA0RD_1LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_944_01 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0LD_1RF1LE_0LD0LB_0RG0RF_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_944_02 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0RD_1LF0RE_1RD1RG_1LB0LA_0RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_944_03 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0RF_1LB0RE_0RC1LB_1RD1RA_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_944_04 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0RF_1LB0RE_0RC1LB_1RD1RA_1LB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_944_05 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0RF_1LB0RE_0RC1RC_1RE1RA_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_944_06 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0RF_1LB0RE_0RC1RC_1RE1RA_1LB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_944_07 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0LE_1LE1LA_0LF0RB_1RC1LD_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_0LD0RE_1RE1RA_0RF0LB_1LC1RD_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_944_08 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0LE_1LE1LA_0LF0RB_1RC1LD_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_0LD0RE_1RE1RA_0RF0LB_1LC1RD_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_944_09 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0LE_1LE1LF_0LF0RB_1RC1LD_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_0LD0RE_1RE1RF_0RF0LB_1LC1RD_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_944_10 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0LG_1LE1LA_0LF0RB_1RC1LD_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_0LD0RG_1RE1RA_0RF0LB_1LC1RD_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_944_11 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0LG_1LE1LA_0LF0RC_1RC1LD_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_0LD0RG_1RE1RA_0RF0LC_1LC1RD_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_944_12 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RA_1RE0LF_1RF0RB_1LD0LF_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_944_13 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RA_1RE0LF_1RF0RB_1LD1LC_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_944_14 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RB_0RE0RA_1LE1RF_0LB0RC_1LF1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.
