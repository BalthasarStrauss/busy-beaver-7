(* SBC7_6739.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6739) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6739_00 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LE0LD_0LC---_1LA0LG_0RG1LE_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RE0RD_0RC---_1RA0RG_0LG1RE_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6739_01 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LE0LD_0LC---_1LA1LG_1RE1LE_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RE0RD_0RC---_1RA1RG_1LE1RE_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6739_02 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LE0LD_0LC1LA_1LA0LA_0RA1LE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RE0RD_0RC1RA_1RA0RA_0LA1RE_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6739_03 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LE0LD_0LC1RB_1LF0LA_0RA0RD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RE0RD_0RC1LB_1RF0RA_0LA0LD_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6739_04 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LE0LD_0RB0LB_1RF1LE_1RA1RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6739_05 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LE0LD_0RB0LG_1RF1LE_1RA1RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6739_06 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LE0LD_1RC0LB_1RF1LE_1RA1RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6739_07 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LE0LD_1RC0LG_1RF1LE_1RA1RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=00 d1=10 d1a=11 *)
Lemma sbc7_6739_08 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LE0LD_1RE0LB_1RF1LC_1RA0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;0] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=00 d1=10 d1a=11 *)
Lemma sbc7_6739_09 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LE0LD_1RE0LB_1RF1LC_1RA0RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;0] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_6739_10 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LF1LD_1RE0RG_0LF1RE_1RE1RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6739_11 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LF1RD_1RF1LE_0LA0LD_1RC1RA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_6739_12 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RA0LD_0RE1LD_0LC0LB_1RA0LE_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_6739_13 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RA0LD_1LE0LB_0RF0RC_1RG0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_6739_14 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RA0LD_1LE0LB_0RF1RC_1RG0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.
