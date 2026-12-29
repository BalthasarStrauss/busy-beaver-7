(* SBC7_6464.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6464) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6464_00 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LB---_0LF1LE_0LD0LD_1RF1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_6464_01 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LB0LE_0RC1LB_1RF1LC_1RG---_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;1;0;1] [1;1] [0;1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6464_02 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LD---_0LF1LE_0LD0LD_1RF1RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6464_03 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LD---_0LF1LE_0LD0LD_1RF1RG_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6464_04 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LD---_0LF1LE_0LD0LD_1RF1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6464_05 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LD---_0LF1LE_0LD0RD_1RF1RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6464_06 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LD---_0LF1LE_0LD0RD_1RF1RG_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6464_07 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LD---_0LF1LE_1RD0LD_1RF1RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6464_08 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LD---_0LF1LE_1RD0LD_1RF1RG_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6464_09 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LD0RE_0LF1LC_---1LC_1RF1RG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6464_10 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LD0RE_0LF1LC_---1LC_1RF1RG_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6464_11 : ~halts (TM_from_str "1RB0RF_1RC1LD_0RD---_1LE0RE_0LB1RF_0LG0LA_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0LD---_1RE0LE_0RB1LF_0RG0RA_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6464_12 : ~halts (TM_from_str "1RB0RF_1RC1LD_0RD---_1LE0RE_0LB1RF_1LA0LG_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0LD---_1RE0LE_0RB1LF_1RA0RG_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6464_13 : ~halts (TM_from_str "1RB0RF_1RC1LD_0RD0LA_1LE1LB_0LB1RG_1RC0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0LD0RA_1RE1RB_0RB1LG_1LC0RE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6464_14 : ~halts (TM_from_str "1RB0RF_1RC1LD_0RD0LA_1LE1LF_0LB0RF_1RC0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0LD0RA_1RE1RF_0RB0LF_1LC0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
