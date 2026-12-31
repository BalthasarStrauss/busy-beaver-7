(* SBC7_10578.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10578) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10578_00 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RE_1LC0LB_1LG0RF_1RC---_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB0LE_1RC0RB_1RG0LF_1LC---_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10578_01 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RE_1LC0LB_1LG0RF_1RC---_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB0LE_1RC0RB_1RG0LF_1LC---_1LG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10578_02 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RE_1LC0LB_1LG1RF_0LG---_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB0LE_1RC0RB_1RG1LF_0RG---_1RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10578_03 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RE_1RE0LB_1LF0RG_1RA1LC_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB0LE_1LE0RB_1RF0LG_1LA1RC_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10578_04 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RF_1LE0LB_1LC1RA_1LD0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB0LF_1RE0RB_1RC1LA_1RD0LG_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_10578_05 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RF_1RF1LE_0LA0LD_0RE0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_10578_06 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RF_1RF1LE_0LA0LD_0RE0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_10578_07 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RF_1RF1LE_0LA0LD_0RE1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_10578_08 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RF_1RF1LE_0LA0LD_0RE1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10578_09 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RE_0LA1LD_0LA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10578_10 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RE_0LA1LD_0LA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10578_11 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RE_0LA1LD_0RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10578_12 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RE_0LA1LD_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10578_13 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RE_0LA1LD_0RD0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10578_14 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RE_0LA1LD_0RD0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.
