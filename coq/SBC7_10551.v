(* SBC7_10551.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10551) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10551_00 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LF1LD_1RA0RE_---0LB_1RA1RG_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10551_01 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LF1LD_1RA0RE_---0LB_1RA1RG_0LE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10551_02 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LF1LD_1RA0RE_---0LB_1RA1RG_1LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10551_03 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LF1LD_1RA0RE_---0LB_1RA1RG_1LG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10551_04 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LF1LD_1RA0RE_---0LB_1RA1RG_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_10551_05 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LF1LD_1RE0RG_0LC0RE_1RA1RD_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10551_06 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LG0LD_0LE1LC_1LF0RA_0RA1RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_10551_07 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RA0LD_0LB1LE_0LG0LB_0RA0LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_10551_08 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RA0LD_0LB1LE_1LF0LB_0RA0LG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_10551_09 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RA0LD_0LB1LE_1LG0LB_0RA0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10551_10 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RA0LD_1LE0LA_1LC0LG_0RA1RC_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 1%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10551_11 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RA0LD_1LE0LA_1LC1LG_0RA1RC_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 1%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10551_12 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RB0LD_0LE0LC_1LB1RF_1RA0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_1LB0RD_0RE0RC_1RB1LF_1LA0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10551_13 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RB0LD_1LE0LC_1LB1RA_1RA0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_1LB0RD_1RE0RC_1RB1LA_1LA0LG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10551_14 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RB0LD_1LE0LC_1LB1RA_1RA0RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_1LB0RD_1RE0RC_1RB1LA_1LA0LG_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
