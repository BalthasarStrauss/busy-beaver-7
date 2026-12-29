(* SBC7_2994.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2994) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_2994_00 : ~halts (TM_from_str "1RB0LD_1RC1LG_0RD0RF_1LE0RB_0LA0LD_1RG---_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_2994_01 : ~halts (TM_from_str "1RB0LD_1RC1LG_0RD0RF_1LE0RB_0LA0LD_1RG---_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_2994_02 : ~halts (TM_from_str "1RB0LD_1RC1LG_0RD1LA_0LE1RF_1LC1RB_0RB0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_0LD1RA_0RE1LF_1RC1LB_0LB0RC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2994_03 : ~halts (TM_from_str "1RB0LD_1RC1LG_0RD1LD_1RE1RF_1LA0LB_0RG---_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2994_04 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA---_0LF0RE_1LF0RE_0RG0LC_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA---_0RF0LE_1RF0LE_0LG0RC_1RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2994_05 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RA_1LF1LE_0RA---_1RF0RB_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2994_06 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RB_1LE1LB_0LA0LF_0LA1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LB_1RE1RB_0RA0RF_0RA1LC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2994_07 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RB_1LE1LB_0LA0LF_0LA1RC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LB_1RE1RB_0RA0RF_0RA1LC_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2994_08 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RB_1LE1LB_0LF0LF_0LA1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LB_1RE1RB_0RF0RF_0RA1LC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2994_09 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RB_1LE1LB_0LF0LF_0LA1RC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LB_1RE1RB_0RF0RF_0RA1LC_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2994_10 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RB_1LE1LB_0RB0LF_0LA1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LB_1RE1RB_0LB0RF_0RA1LC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2994_11 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RB_1LE1LB_0RB0LF_0LA1RC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LB_1RE1RB_0LB0RF_0RA1LC_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2994_12 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RB_1LE1LB_0RD0LF_0LA1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LB_1RE1RB_0LD0RF_0RA1LC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2994_13 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RB_1LE1LB_0RD0LF_0LA1RC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LB_1RE1RB_0LD0RF_0RA1LC_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2994_14 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RB_1LE1LB_1LB0LF_0LA1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LB_1RE1RB_1RB0RF_0RA1LC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
