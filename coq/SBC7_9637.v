(* SBC7_9637.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9637) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=001110 d1a=- *)
Lemma sbc7_9637_00 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LB0RF_1LC0LA_1LG0LD_1LF1RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_1RB0LF_1RC0RA_1RG0RD_1RF1LA_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;0;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9637_01 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0LF_0LC0LA_0LB0LG_0LA0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD0RF_0RC0RA_0RB0RG_0RA0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9637_02 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0LF_0LC0LA_0LB0LG_0LA0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD0RF_0RC0RA_0RB0RG_0RA0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9637_03 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0LF_0LC0LA_0LB0LG_0LA0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD0RF_0RC0RA_0RB0RG_0RA0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9637_04 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0LF_0LC0LA_0LB0LG_0LA0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD0RF_0RC0RA_0RB0RG_0RA0LA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9637_05 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0LF_0LC0LA_0LB1LG_0LA0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD0RF_0RC0RA_0RB1RG_0RA0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1100 d1a=11 *)
Lemma sbc7_9637_06 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0LG_1LA0RB_0LF1LC_0RB0RA_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;1;0;0] [1;1;1;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1001 d1a=1 *)
Lemma sbc7_9637_07 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0LG_1LA0RB_0LF1LC_1LB0RA_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;0;0;1] [1;1;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_9637_08 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0RD_0RF0LA_0LC1LG_1LD1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_9637_09 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0RD_0RF0LA_0LC1LG_1RA0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_9637_10 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0RD_0RF0LA_0LC1LG_1RA1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_9637_11 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0RD_0RF0LA_0LC1RD_1RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_9637_12 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0RD_0RF0LA_0LC1RD_1RA1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_9637_13 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0RF_1RB0LE_1RG1LC_0RA0LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9637_14 : ~halts (TM_from_str "1RB1LE_1RC1RD_1RD---_1LE1RE_0RG0LF_0LA0LB_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.
