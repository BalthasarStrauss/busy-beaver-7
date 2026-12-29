(* SBC7_4446.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4446) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4446_00 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA0RF_1RD---_0RB1LA_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4446_01 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA0RF_1RD---_0RB1LC_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4446_02 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA1LF_0LF0LA_0RG---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA1RF_0RF0RA_0LG---_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4446_03 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LE1LA_1RB0RF_0LD1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RE1RA_1LB0LF_0RD1RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4446_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1RA0LF_1RA---_1LD0LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1LA0RF_1LA---_1RD0RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4446_05 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1RA0LF_1RA---_1LD1LC_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1LA0RF_1LA---_1RD1RC_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4446_06 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1RA0LF_1RA---_1LD1LC_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1LA0RF_1LA---_1RD1RC_0LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_4446_07 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1RA1LA_1RF---_1RD0RA_1LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4446_08 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0RD_0RB1LA_1RF---_1LA0RD_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4446_09 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0RD_0RB1LA_1RF---_1LA1LG_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4446_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0RD_0RB1RE_1LF---_0RG0LB_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4446_11 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RB0LD_1LA1RE_0LF0LC_0RA---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LB0RD_1RA1LE_0RF0RC_0LA---_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4446_12 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RB0LD_1LA1RE_0LF0LC_0RA---_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LB0RD_1RA1LE_0RF0RC_0LA---_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4446_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RB0LD_1LA1RE_0LF0LC_0RA---_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LB0RD_1RA1LE_0RF0RC_0LA---_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4446_14 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RB0LD_1LA1RE_0LF0LC_0RA---_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LB0RD_1RA1LE_0RF0RC_0LA---_1RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.
