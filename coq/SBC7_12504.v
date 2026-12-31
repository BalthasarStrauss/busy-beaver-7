(* SBC7_12504.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12504) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12504_00 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0RA_0RC1LE_0LF1RF_1LB0LF_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12504_01 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0RA_0RC1LE_1RC0LF_1LE0LF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12504_02 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0RA_0RC1LE_1RC0LF_1LE0LF_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12504_03 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0RA_0RC1LE_1RC0LF_1LE1RF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12504_04 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0RA_0RC1LE_1RD0LF_1LB0LF_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12504_05 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0RA_0RC1LE_1RF0LE_0LD0RA_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12504_06 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0RA_0RC1RE_---1LF_1LG0LF_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_12504_07 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0RA_1LB0RE_0LC0LF_1LE0RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LD_1RD0LA_1RB0LE_0RC0RF_1RE0LF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=- *)
Lemma sbc7_12504_08 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0RA_1LF0LE_---1LD_0LA1LF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_12504_09 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0RA_1RB0LE_0LC0LF_1LE1LC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LD_1RD0LA_1LB0RE_0RC0RF_1RE1RC_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=- *)
Lemma sbc7_12504_10 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0RA_1RF0LE_---1LD_0LA1LF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12504_11 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD1RF_0LF0LE_1LD1RC_0RB0LA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12504_12 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD1RF_0LF0LE_1LD1RE_0RB0LA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12504_13 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD1RF_0LF1LE_0RE0LC_0RB1LA_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12504_14 : ~halts (TM_from_str "1RB1RG_1RC0RD_1RD---_0LD1LE_1LF0LD_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
