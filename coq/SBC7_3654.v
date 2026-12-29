(* SBC7_3654.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3654) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_3654_00 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_0LF0LA_1LD0RC_0LG---_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_3654_01 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_0LF0LA_1LD0RE_0LG---_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_3654_02 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_0LF0LA_1LD0RE_0LG---_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3654_03 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_0LF0LA_1LD1RG_0RA---_1LG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3654_04 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_0LF0LA_1LD1RG_0RA---_1LG1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3654_05 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_0RF0LA_1LD0LG_1LF1RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3654_06 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_0RF0LA_1LD0RG_1LG1RC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3654_07 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_0RF0LA_1LD1RF_1RG1LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3654_08 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_1LF0LA_1LD1RG_1RG---_1LG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3654_09 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_1RB0LA_1LD1RF_1RG1LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3654_10 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_1RF0LA_1LD0LG_1LA0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3654_11 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RB_0LB0LE_1LF0RA_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD0LB_0RB0RE_1RF0LA_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3654_12 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RB_0LB0LE_1LF0RB_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD0LB_0RB0RE_1RF0LB_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3654_13 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RB_0LB0LE_1LF1RD_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD0LB_0RB0RE_1RF1LD_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3654_14 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RB_0LE0LE_1LF0RB_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD0LB_0RE0RE_1RF0LB_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
