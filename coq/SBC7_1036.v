(* SBC7_1036.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1036) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1036_00 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0RA_1RE0LF_1RF0RB_1LD1LE_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1036_01 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0RA_1RE0LF_1RF0RB_1LD1LG_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1036_02 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0RA_1RE0LF_1RF0RB_1LD1RG_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1036_03 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0RA_1RE0LF_1RF0RG_1LD0LF_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1036_04 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0RA_1RE0LF_1RF0RG_1LD0LF_1RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1036_05 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0RA_1RE0LF_1RF0RG_1LD1LC_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1036_06 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0RA_1RE0LF_1RF0RG_1LD1LC_1RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1036_07 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0RC_1RE0LF_1LD0RA_0LG0RB_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1036_08 : ~halts (TM_from_str "1RB---_1RC1LG_0RD1RE_1LE1RD_1RF0RC_1RA0LB_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1036_09 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0RD_1RG1RE_0RA0RF_1RD0RC_1LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1036_10 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0RD_1RG1RE_1RA0RF_1RD0RC_1LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1036_11 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0RF_1LE0LD_0LF0LB_1LA1RB_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_1RD0LF_1RE0RD_0RF0RB_1RA1LB_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1036_12 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0RF_1LE0LD_0LF0LB_1LA1RB_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_1RD0LF_1RE0RD_0RF0RB_1RA1LB_0LE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_1036_13 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0RF_1LF0LE_0LD0RB_0RB0LB_1RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_1RD0LF_1RF0RE_0RD0LB_0LB0RB_1LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1036_14 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0RF_1LF0LE_0LD0RB_0RB0LG_1RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_1RD0LF_1RF0RE_0RD0LB_0LB0RG_1LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
