(* SBC7_10381.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10381) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10381_00 : ~halts (TM_from_str "1RB1LG_1LC0RE_1RF1LD_0RE1RF_1RA0LB_---0RA_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10381_01 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_1LE0LB_1RE0RA_1RA0LB_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10381_02 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_1LE0LB_1RE0RA_1RA0LD_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10381_03 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_1LE0LB_1RE0RA_1RA1RG_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10381_04 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_1LE0RA_1LA0LG_1RB1LA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_---0RD_1RE0LA_1RA0RG_1LB1RA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10381_05 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_1LE0RA_1LA0LG_1RB1LF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_---0RD_1RE0LA_1RA0RG_1LB1RF_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10381_06 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_1LE0RF_1LA0LG_1RB1LA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_---0RD_1RE0LF_1RA0RG_1LB1RA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10381_07 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_1LE0RF_1LA0LG_1RB1LF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_---0RD_1RE0LF_1RA0RG_1LB1RF_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10381_08 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_1LE1LE_1LA0LG_1RB1LA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_---0RD_1RE1RE_1RA0RG_1LB1RA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10381_09 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_1LE1LE_1LA0LG_1RB1LF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_---0RD_1RE1RE_1RA0RG_1LB1RF_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10381_10 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_1RE1LF_0RF1LB_0LA1RE_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_---0RD_1LE1RF_0LF1RB_0RA1LE_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=011111 d1a=- *)
Lemma sbc7_10381_11 : ~halts (TM_from_str "1RB1LG_1LC0RF_---1RD_1LA0RE_1LF0RA_0LA0RC_0LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_---1LD_1RA0LE_1RF0LA_0RA0LC_0RE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=011111 d1a=- *)
Lemma sbc7_10381_12 : ~halts (TM_from_str "1RB1LG_1LC0RF_---1RD_1LA0RE_1LF0RA_0LA0RC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_---1LD_1RA0LE_1RF0LA_0RA0LC_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=011111 d1a=- *)
Lemma sbc7_10381_13 : ~halts (TM_from_str "1RB1LG_1LC0RF_---1RD_1LA0RE_1LF0RA_0LA0RC_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_---1LD_1RA0LE_1RF0LA_0RA0LC_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10381_14 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LA0RD_1LA0RE_0RB0LD_1RD---_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
