(* SBC7_7408.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7408) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7408_00 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB0LF_0RE0LG_1LF0RA_1LB1LD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_1LB0RF_0LE0RG_1RF0LA_1RB1RD_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_7408_01 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB0LF_0RE0LG_1LF0RA_1RF1LD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_1LB0RF_0LE0RG_1RF0LA_1LF1RD_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7408_02 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB0LF_0RE1LG_1LF0RA_1LB1LD_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_1LB0RF_0LE1RG_1RF0LA_1RB1RD_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7408_03 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB0LF_1LE---_1RG0RF_0RB1RE_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7408_04 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB0LF_1LE0RG_0RD0RF_0RB1RE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7408_05 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB0LF_1LE1RG_0RD0RF_0RB1RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7408_06 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RF0LC_1RA0RG_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7408_07 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RF0LC_1RA0RG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7408_08 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RF0LD_1RA0RG_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7408_09 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RF0RF_1RA0RG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7408_10 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_0LE---_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7408_11 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_0LE---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7408_12 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1LB---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7408_13 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1LB---_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7408_14 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1LB---_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.
