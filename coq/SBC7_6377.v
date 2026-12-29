(* SBC7_6377.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6377) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6377_00 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_0RB1RC_1RF0LD_0RB1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6377_01 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_0RD0LB_1RF1LC_0RB1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6377_02 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1LA---_0RA0RA_0LB0LG_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_0RE0RD_1RA---_0LA0LA_0RB0RG_1RF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6377_03 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1LA---_0RA0RA_1LB0LG_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_0RE0RD_1RA---_0LA0LA_1RB0RG_1RF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6377_04 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1LA---_0RA0RE_0LB0LG_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_0RE0RD_1RA---_0LA0LE_0RB0RG_1RF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6377_05 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1LC0LE_0RA0RG_1RB0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6377_06 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1LC0LE_0RA0RG_1RB1RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6377_07 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1LC1RB_0RA0RG_1RB0LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6377_08 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1LC1RB_0RA0RG_1RB1RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6377_09 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1LC1RB_0RA0RG_1RB1RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6377_10 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1LC1RD_0RA0RG_0LE0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6377_11 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1LC1RD_0RA0RG_1RB0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100001 d1=101001 d1a=101 *)
Lemma sbc7_6377_12 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1RD1LC_1RF0LD_0RB0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;1;0;0;1] [0;1;0;1;0;1] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6377_13 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0RD_---0LB_1RF1RB_0RB1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6377_14 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0RD_---1RC_1RF0LF_0RB1LG_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
