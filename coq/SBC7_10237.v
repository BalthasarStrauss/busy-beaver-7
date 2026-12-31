(* SBC7_10237.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10237) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10237_00 : ~halts (TM_from_str "1RB1LG_0RC0LE_0LD1RB_0RE0LF_1LF0RA_0LA---_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0RD1LB_0LE0RF_1RF0LA_0RA---_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10237_01 : ~halts (TM_from_str "1RB1LG_0RC0LE_0LD1RE_0LE---_0RF0RD_1LG0RB_0LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10237_02 : ~halts (TM_from_str "1RB1LG_0RC0LE_0LD1RE_0LE---_0RF0RD_1LG0RB_0LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10237_03 : ~halts (TM_from_str "1RB1LG_0RC0LE_0LD1RE_0RE1LF_1LC0RF_0LA0RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10237_04 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD---_1LE0RF_0LF0LB_0LA0RF_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD---_1RE0LF_0RF0RB_0RA0LF_1RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_10237_05 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD---_1LE0RF_0LF0LB_0LA0RF_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD---_1RE0LF_0RF0RB_0RA0LF_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_10237_06 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD---_1LE0RF_0LF0LB_0LA0RF_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD---_1RE0LF_0RF0RB_0RA0LF_1RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_10237_07 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD---_1LE0RF_0LF0LB_0LA0RF_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD---_1RE0LF_0RF0RB_0RA0LF_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10237_08 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD---_1LE0RF_0LF0LB_0LA0RF_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD---_1RE0LF_0RF0RB_0RA0LF_1RA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10237_09 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD---_1LE0RF_0LF0LB_0LA0RF_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD---_1RE0LF_0RF0RB_0RA0LF_1RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10237_10 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD---_1LE0RF_0LF0LB_0LA0RF_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD---_1RE0LF_0RF0RB_0RA0LF_1RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10237_11 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD---_1LE0RF_0LF0LB_0LA1LC_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD---_1RE0LF_0RF0RB_0RA1RC_1RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_10237_12 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD---_1LE0RF_0LF0LB_0LA1LC_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD---_1RE0LF_0RF0RB_0RA1RC_1RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_10237_13 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD---_1LE0RF_0LF0LB_0LA1LC_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD---_1RE0LF_0RF0RB_0RA1RC_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10237_14 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD---_1LE0RF_0LF0LB_0LA1RB_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD---_1RE0LF_0RF0RB_0RA1LB_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
