(* SBC7_602.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 602) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_602_00 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_1RE0RD_1LC0RF_1RG1RA_1RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_602_01 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_1RF1RA_0LF0RD_0RG0RF_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_602_02 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_1RF1RA_0LG0RD_0RE0RF_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_602_03 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_1RF1RA_0LG0RD_0RE0RF_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_602_04 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_1RF1RA_0LG0RD_0RE0RF_1RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_602_05 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LC_1LB0RG_1LF1LE_0LD1LA_1RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1LD0RC_1RB0LG_1RF1RE_0RD1RA_1LD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_602_06 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LD_0LB0RE_0RF0LB_1RG0RD_0RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001101 d1=000101 d1a=- *)
Lemma sbc7_602_07 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0RC_1LE1RG_1RD0LF_1LD0LB_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1LD0LC_1RE1LG_1LD0RF_1RD0RB_1LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1;0;1] [0;0;0;1;0;1] [1;1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_602_08 : ~halts (TM_from_str "1RB---_1LC0LE_1RE0LD_1LB0LB_0LC1RF_0RG0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1LE0RD_1RB0RB_0RC1LF_0LG0LG_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_602_09 : ~halts (TM_from_str "1RB---_1LC0LE_1RE0LD_1LB1LF_0LC1RF_0RG1LB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1LE0RD_1RB1RF_0RC1LF_0LG1RB_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_602_10 : ~halts (TM_from_str "1RB---_1LC0LE_1RE0RD_0LB1LD_0LA0RF_1RG0LE_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_602_11 : ~halts (TM_from_str "1RB---_1LC0LE_1RE0RD_0LB1LD_0LA0RF_1RG1RA_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_602_12 : ~halts (TM_from_str "1RB---_1LC0LE_1RE0RD_0LB1LD_0LA0RF_1RG1RD_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_602_13 : ~halts (TM_from_str "1RB---_1LC0LE_1RE0RD_0LB1LD_1LD0RF_1RG1RA_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_602_14 : ~halts (TM_from_str "1RB---_1LC0LE_1RE0RD_0RE0LC_1LF0RG_0LE0LB_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
