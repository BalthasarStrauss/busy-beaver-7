(* SBC7_3081.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3081) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3081_00 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD0LA_1LE0RE_0LF1LG_1RB1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1LC_0LD0RA_1RE0LE_0RF1RG_1LB1RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3081_01 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD0LA_1LE0RE_0LF1LG_1RC1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1LC_0LD0RA_1RE0LE_0RF1RG_1LC1RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3081_02 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD0RG_1LD1RA_1LC1LF_0LE1LB_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3081_03 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD0RG_1LD1RA_1RA1LF_0LE1LB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3081_04 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD0RG_1LD1RA_1RA1LF_0LE1LB_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_3081_05 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD0RG_1LD1RA_1RB1LF_0LE1LB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_3081_06 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD0RG_1LD1RA_1RB1LF_0LE1LB_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_3081_07 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD0RG_1LD1RA_1RC1LF_0LE1LB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_3081_08 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD0RG_1LD1RA_1RC1LF_0LE1LB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_3081_09 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD0RG_1LD1RA_1RC1LF_0LE1LB_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_3081_10 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD0RG_1LD1RA_1RE1LF_0LE1LB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_3081_11 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD1RG_1LD1RA_1RB1LF_0LE1LC_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_3081_12 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD1RG_1LD1RA_1RE1LF_0LE1LC_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=101 d1a=101 *)
Lemma sbc7_3081_13 : ~halts (TM_from_str "1RB0LE_0LB1RC_1LD1RG_---1LE_1LF0RA_1LA0LD_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1LC_1RD1LG_---1RE_1RF0LA_1RA0RD_1LB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0] [1;0;1] [1;1;1] [1;0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3081_14 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_1LA0RA_0RF1LE_0LD1RG_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
