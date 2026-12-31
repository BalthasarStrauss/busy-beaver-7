(* SBC7_9101.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9101) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_9101_00 : ~halts (TM_from_str "1RB1LE_0RC0LG_0RD1RB_1LE1RA_0LF1LB_0LA0RB_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_9101_01 : ~halts (TM_from_str "1RB1LE_0RC0LG_0RD1RB_1LE1RA_0LF1LB_0LA0RB_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_9101_02 : ~halts (TM_from_str "1RB1LE_0RC0LG_0RD1RF_1LD1LE_0LA0LB_0RC1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_0LD1LF_1RD1RE_0RA0RB_0LC1LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_9101_03 : ~halts (TM_from_str "1RB1LE_0RC0LG_0RD1RF_1LD1LE_0LA0LB_0RC1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_0LD1LF_1RD1RE_0RA0RB_0LC1LF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_9101_04 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LC0RD_0RG0LE_0LF0LF_1LG---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RC0LD_0LG0RE_0RF0RF_1RG---_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9101_05 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LC1RD_0RF0LA_0LA0LB_0RA0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9101_06 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LC1RD_0RF0LA_0LA0LB_0RA0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9101_07 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LC1RD_0RF0LA_0LA0LB_0RA0RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9101_08 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LC1RD_0RF0LA_0LA0LB_0RA0RB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9101_09 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LC1RD_0RF0LA_0LA1LC_0RA0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9101_10 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LC1RD_0RF0LA_0LA1LC_0RA0RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9101_11 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LC1RD_0RF0LA_0LA1LC_0RA0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9101_12 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LC1RD_0RF0LA_0LA1LC_0RA0RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9101_13 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LC1RD_0RF0LA_0LA1LC_0RA0RB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9101_14 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LC1RD_0RF0LA_0LA1LE_0RA0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
