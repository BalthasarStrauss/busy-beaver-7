(* SBC7_11980.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11980) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11980_00 : ~halts (TM_from_str "1RB1RF_1LB0LC_1RD0LA_0RE0LD_1LA1RA_0RG---_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11980_01 : ~halts (TM_from_str "1RB1RF_1LB0LC_1RD0LA_0RE1LA_1LA1RA_0RG---_1LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11980_02 : ~halts (TM_from_str "1RB1RF_1LB0LC_1RD0LA_0RE1LA_1LA1RA_1LA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11980_03 : ~halts (TM_from_str "1RB1RF_1LB0LC_1RD0LA_0RE1LA_1LF1RA_0RG---_0RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11980_04 : ~halts (TM_from_str "1RB1RF_1LB0LC_1RD0LA_0RE1LA_1LG1LF_0RG---_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11980_05 : ~halts (TM_from_str "1RB1RF_1LB0LC_1RD0LA_0RE1LF_1LG1RA_0RG---_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11980_06 : ~halts (TM_from_str "1RB1RF_1LB0LC_1RD0LA_0RE1LG_0LA1RC_0LC0RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11980_07 : ~halts (TM_from_str "1RB1RF_1LB0LC_1RD0LA_0RE1LG_1LF1RC_0LC0RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_11980_08 : ~halts (TM_from_str "1RB1RF_1LB0RC_0RD1LA_1RE0LE_0LF0RA_1LD1LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_11980_09 : ~halts (TM_from_str "1RB1RF_1LB0RC_0RD1LA_1RE0LE_0LF0RA_1LD1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11980_10 : ~halts (TM_from_str "1RB1RF_1LB0RC_1LE0RD_1LA0LA_1LA0RF_---0LG_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB0LC_1RE0LD_1RA0RA_1RA0LF_---0RG_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11980_11 : ~halts (TM_from_str "1RB1RF_1LB0RC_1LE0RD_1LA0RE_1LA0RF_---0LG_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB0LC_1RE0LD_1RA0LE_1RA0LF_---0RG_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11980_12 : ~halts (TM_from_str "1RB1RF_1LB0RC_1LE1RD_0RC1LB_1LA0RF_---0LG_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB0LC_1RE1LD_0LC1RB_1RA0LF_---0RG_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11980_13 : ~halts (TM_from_str "1RB1RF_1LB0RC_1RE0RD_1RC1RG_1LA0LF_1LE1LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11980_14 : ~halts (TM_from_str "1RB1RF_1LB0RC_1RE0RD_1RC1RG_1LA0LF_1RF1LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.
