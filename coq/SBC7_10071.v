(* SBC7_10071.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10071) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10071_00 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1LG_1LE1RC_0LA1RC_0LB1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1RG_1RE1LC_0RA1LC_0RB1RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10071_01 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1LG_1LE1RC_0LA1RC_0LB1LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1RG_1RE1LC_0RA1LC_0RB1RC_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10071_02 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1LG_1LE1RC_0LA1RC_1RC1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1RG_1RE1LC_0RA1LC_1LC1RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101111 d1=101101 d1a=1 *)
Lemma sbc7_10071_03 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD1RD_0LG1LE_1LA0RB_0LG---_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_1RD1LD_0RG1RE_1RA0LB_0RG---_1RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10071_04 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD---_1LB1RF_0LA1LB_0RG0LE_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10071_05 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD---_1LB1RF_0LA1LF_0RG0LE_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=- *)
Lemma sbc7_10071_06 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RB_1LB0RA_---0LA_0RG0LG_0LD0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=- *)
Lemma sbc7_10071_07 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RB_1LB0RA_---0LA_0RG0LG_1LF0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=111011 d1a=11 *)
Lemma sbc7_10071_08 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RB_1LB0RA_---0LA_0RG0LG_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_10071_09 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RB_1LE0RA_0LA1LC_0RG0LG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10071_10 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RC_1LB0RF_1LB0LE_1RA0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10071_11 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RC_1LB0RF_1LB0LE_1RA1RG_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10071_12 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RC_1LB0RG_0RF0LE_0LD0RC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10071_13 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RC_1LB0RG_1LB1RF_0LB0RC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10071_14 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RC_1LE0RF_1LB0LE_1RA0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
