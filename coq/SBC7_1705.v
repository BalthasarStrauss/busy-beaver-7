(* SBC7_1705.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1705) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1705_00 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LG_1LA0LG_0LC1LF_1LB---_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0RG_1RA0RG_0RC1RF_1RB---_0RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1705_01 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LG_1LA0LG_0LC1LF_1RC---_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0RG_1RA0RG_0RC1RF_1LC---_0RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1705_02 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LG_1LA0LG_0LC1LF_1RC---_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0RG_1RA0RG_0RC1RF_1LC---_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=0010 d1a=- *)
Lemma sbc7_1705_03 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0RB_1LB1RA_---0LF_1RC0LG_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0LB_1RB1LA_---0RF_1LC0RG_1RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=110110 d1a=11 *)
Lemma sbc7_1705_04 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0RC_0RE0RG_1LF1RA_0LA0LB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_1705_05 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0RC_1LA0RB_0RE0LF_0LG---_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_1705_06 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0RC_1LA0RB_0RE0LF_0LG---_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_1705_07 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0RE_0LA0RF_0LF0RD_0RG0LB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=0010 d1a=- *)
Lemma sbc7_1705_08 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0RF_1LB1RA_---0LF_1RC0LG_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0LF_1RB1LA_---0RF_1LC0RG_1RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1705_09 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD1LF_1LA0LF_0LB1RA_---0RG_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1705_10 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD1RF_0LB---_0LA1LE_1RG0RG_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1705_11 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD1RF_0LE---_0LA1LE_1RG0RG_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1705_12 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD1RG_1LA0LF_0LC1LF_0LB0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD1LG_1RA0RF_0RC1RF_0RB0LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_1705_13 : ~halts (TM_from_str "1RB0LB_1RC1LF_0LC1RD_1RE---_1LA0RB_1RF0LG_1RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=100101 d1a=1001 *)
Lemma sbc7_1705_14 : ~halts (TM_from_str "1RB0LB_1RC1LF_0RD---_0RE0RG_0LF1RD_1LA0LB_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;1;0] 15000%N. Qed.
