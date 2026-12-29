(* SBC7_2978.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2978) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2978_00 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LG1LE_1RD1LF_0LA1RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1RG1RE_1LD1RF_0RA1LC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2978_01 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RE_0LG1LC_1RF1RB_1LG0RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LE_0RG1RC_1LF1LB_1RG0LE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2978_02 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RE_1LG1LC_1RC0RF_0LA1LA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LE_1RG1RC_1LC0LF_0RA1RA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2978_03 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RD_0LE0RC_0LB0RF_0RG---_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2978_04 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RD_0LE0RC_0LB0RF_0RG---_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2978_05 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RD_0LE0RC_0LB0RF_0RG---_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2978_06 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RD_0LE0RC_0LB0RF_0RG---_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2978_07 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RD_0LE0RC_0LB0RF_0RG---_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2978_08 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RD_0LE0RC_0LG0RF_0RG---_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2978_09 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RD_0LE0RC_0LG0RF_0RG---_1RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2978_10 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RD_0LE0RC_1LA0RF_0RG---_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2978_11 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RD_0LE0RC_1LA0RF_0RG---_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2978_12 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RD_0LE0RC_1LA0RF_0RG---_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2978_13 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RD_0LE0RC_1LA0RF_0RG---_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2978_14 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA1RD_0LE0RC_1LA0RF_0RG---_1RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
