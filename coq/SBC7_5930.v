(* SBC7_5930.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5930) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5930_00 : ~halts (TM_from_str "1RB0RE_1LC0RC_0LD0LB_1LA0LG_1RD1RF_0RA---_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_0RD0RB_1RA0RG_1LD1LF_0LA---_0RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5930_01 : ~halts (TM_from_str "1RB0RE_1LC0RC_0LD0LB_1LA0LG_1RD1RF_0RA---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_0RD0RB_1RA0RG_1LD1LF_0LA---_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_5930_02 : ~halts (TM_from_str "1RB0RE_1LC0RC_0LD0LB_1LA0LG_1RD1RF_0RA---_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_0RD0RB_1RA0RG_1LD1LF_0LA---_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [0;1;0;0;1;0] [1;0;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5930_03 : ~halts (TM_from_str "1RB0RE_1LC0RC_0LD0LB_1LA0LG_1RD1RF_0RA---_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_0RD0RB_1RA0RG_1LD1LF_0LA---_0RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5930_04 : ~halts (TM_from_str "1RB0RE_1LC0RC_0LD0LB_1LA0LG_1RD1RF_0RA---_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_0RD0RB_1RA0RG_1LD1LF_0LA---_0RB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5930_05 : ~halts (TM_from_str "1RB0RE_1LC0RC_0LD0LC_1RE1LC_0RF---_1LE1RG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5930_06 : ~halts (TM_from_str "1RB0RE_1LC0RC_0LD0LC_1RE1LC_0RF---_1LE1RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5930_07 : ~halts (TM_from_str "1RB0RE_1LC0RC_0LD0LC_1RE1LC_0RF---_1RC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5930_08 : ~halts (TM_from_str "1RB0RE_1LC0RC_0LD0LC_1RE1LC_0RF---_1RC1RG_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5930_09 : ~halts (TM_from_str "1RB0RE_1LC0RC_0LD0LC_1RE1LC_0RF---_1RG0LE_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5930_10 : ~halts (TM_from_str "1RB0RE_1LC0RC_0LD0LC_1RE1LC_0RF---_1RG0LE_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5930_11 : ~halts (TM_from_str "1RB0RE_1LC0RC_0LD0LC_1RE1LC_0RF---_1RG1RG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5930_12 : ~halts (TM_from_str "1RB0RE_1LC0RC_0LD0RC_1RE1LF_0RB0LG_0LE0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_0RD0LC_1LE1RF_0LB0RG_0RE0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_5930_13 : ~halts (TM_from_str "1RB0RE_1LC0RC_0LD1LB_1LA0LG_1RD1RF_0RA0LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_0RD1RB_1RA0RG_1LD1LF_0LA0RB_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_5930_14 : ~halts (TM_from_str "1RB0RE_1LC0RC_0LD1LB_1LA0LG_1RD1RF_0RA0LE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_0RD1RB_1RA0RG_1LD1LF_0LA0RE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.
