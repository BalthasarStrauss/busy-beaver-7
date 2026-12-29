(* SBC7_3744.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3744) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0101 d1=1111 d1a=- *)
Lemma sbc7_3744_00 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD---_1LE0RG_1LF1LE_0LB0LG_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3744_01 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1LG_1LE1RB_0LB0RF_0RC0LD_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3744_02 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RF_0RE0LD_1LF1RA_0LG---_1LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3744_03 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB---_0RG0LE_1RF1LE_0RB1LA_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_3744_04 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB0RB_0LF1LA_1LD1LE_1LC1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RB0LB_0RF1RA_1RD1RE_1RC1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_3744_05 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB0RB_0LF1LA_1LD1LE_1LG0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RB0LB_0RF1RA_1RD1RE_1RG0LB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_3744_06 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB0RB_0LF1LA_1LD1LE_1LG0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RB0LB_0RF1RA_1RD1RE_1RG0LB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_3744_07 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB0RB_0LF1LA_1LD1LE_1LG0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RB0LB_0RF1RA_1RD1RE_1RG0LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_3744_08 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB0RB_0LF1LA_1LD1LE_1LG1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RB0LB_0RF1RA_1RD1RE_1RG1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_3744_09 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB0RB_0LF1LA_1LD1LE_1RD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RB0LB_0RF1RA_1RD1RE_1LD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_3744_10 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB0RF_0RB1RE_0LF0LD_1RG1LA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_3744_11 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB0RF_0RB1RE_0LF0LD_1RG1LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_3744_12 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB0RF_0RB1RE_0LF0LD_1RG1LA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=001110 d1a=- *)
Lemma sbc7_3744_13 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB0RG_1LC0LA_1LF1RE_---0LD_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RB0LG_1RC0RA_1RF1LE_---0RD_1RE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;0;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=001110 d1a=- *)
Lemma sbc7_3744_14 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB0RG_1LC0LA_1LF1RE_---0LD_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RB0LG_1RC0RA_1RF1LE_---0RD_1RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;0;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
