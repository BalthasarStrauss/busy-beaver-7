(* SBC7_2975.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2975) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2975_00 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RG_1LE1LA_0LF---_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2975_01 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RG_1LE1LA_0RF---_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2975_02 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RG_1LE1LA_1LF---_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_2975_03 : ~halts (TM_from_str "1RB0LD_1RC1LB_0RD0RB_1LE0RA_0LF---_0RA0LG_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_2975_04 : ~halts (TM_from_str "1RB0LD_1RC1LB_0RD0RB_1LE0RG_0LF---_0RA0LG_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2975_05 : ~halts (TM_from_str "1RB0LD_1RC1LB_0RD1RD_0LE0RC_1LA0RF_0RG---_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2975_06 : ~halts (TM_from_str "1RB0LD_1RC1LB_0RD1RD_0LE0RC_1LA0RF_0RG---_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2975_07 : ~halts (TM_from_str "1RB0LD_1RC1LB_0RD1RD_0LE0RC_1LA0RF_0RG---_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2975_08 : ~halts (TM_from_str "1RB0LD_1RC1LB_0RD1RD_0LE0RC_1LA0RF_0RG---_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2975_09 : ~halts (TM_from_str "1RB0LD_1RC1LB_0RD1RD_0LE0RC_1LA0RF_0RG---_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2975_10 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LF0LE_0RD---_0RB0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1RF0RE_0LD---_0LB0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2975_11 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LF0LE_0RD---_1RC0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1RF0RE_0LD---_1LC0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2975_12 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LF0LE_0RF---_1LB0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1RF0RE_0LF---_1RB0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2975_13 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LF0LE_1RF---_0RB0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1RF0RE_1LF---_0LB0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2975_14 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LF0LE_1RF---_1LG0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1RF0RE_1LF---_1RG0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
