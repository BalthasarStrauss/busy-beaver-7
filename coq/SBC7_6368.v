(* SBC7_6368.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6368) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6368_00 : ~halts (TM_from_str "1RB0RF_1LC1RB_1RF0LD_1LE0RE_0LB1RG_1RB1RD_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_6368_01 : ~halts (TM_from_str "1RB0RF_1LC1RC_---1LD_1LE1LB_1RA1LG_1RE1RA_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LC_---1RD_1RE1RB_1LA1RG_1LE1LA_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_6368_02 : ~halts (TM_from_str "1RB0RF_1LC1RC_0LA1LD_1LE0RF_1LF0LB_1RG0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LC_0RA1RD_1RE0LF_1RF0RB_1LG0RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_6368_03 : ~halts (TM_from_str "1RB0RF_1LC1RC_0LD1LD_1LE0RF_1LF0LB_1RG0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LC_0RD1RD_1RE0LF_1RF0RB_1LG0RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_6368_04 : ~halts (TM_from_str "1RB0RF_1LC1RC_0LE0LD_1LC1LG_1LA0RF_1RA---_1LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LC_0RE0RD_1RC1RG_1RA0LF_1LA---_1RG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_6368_05 : ~halts (TM_from_str "1RB0RF_1LC1RC_0LE0LD_1LC1LG_1LF0RF_1RA---_1LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LC_0RE0RD_1RC1RG_1RF0LF_1LA---_1RG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6368_06 : ~halts (TM_from_str "1RB0RF_1LC1RC_0LE0RD_0RG0RB_0LF1LE_1RA0LA_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6368_07 : ~halts (TM_from_str "1RB0RF_1LC1RC_0LE0RD_0RG0RB_0LF1LE_1RA0RB_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6368_08 : ~halts (TM_from_str "1RB0RF_1LC1RC_0LE0RD_1RA0RB_0LD1LE_0LF1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6368_09 : ~halts (TM_from_str "1RB0RF_1LC1RC_0LE0RD_1RA0RB_0LD1LE_0LF1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6368_10 : ~halts (TM_from_str "1RB0RF_1LC1RC_0LE0RD_1RA0RB_0LD1LE_1RA0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6368_11 : ~halts (TM_from_str "1RB0RF_1LC1RC_0LE0RD_1RA0RB_0LD1LE_1RA1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6368_12 : ~halts (TM_from_str "1RB0RF_1LC1RC_0LE0RD_1RA0RB_0LD1LE_1RA1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6368_13 : ~halts (TM_from_str "1RB0RF_1LC1RC_0LE0RD_1RA0RB_0LF1LE_1RA0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6368_14 : ~halts (TM_from_str "1RB0RF_1LC1RC_0LE0RD_1RA0RB_0LF1LE_1RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
