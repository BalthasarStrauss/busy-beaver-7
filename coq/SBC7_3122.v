(* SBC7_3122.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3122) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_3122_00 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RD0RB_1LA0LB_1RF0LD_1RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_3122_01 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RD1LB_0LD0RA_1LF0LG_1LA0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_1LD1RB_0RD0LA_1RF0RG_1RA0RF_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_3122_02 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RD1RD_1LA0LB_1RF0LD_1RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3122_03 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE0RD_0LC---_0RF1LG_1LG1RC_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3122_04 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1LD_0LC0RG_0RF---_1LB1RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3122_05 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1LD_0LC0RG_0RF---_1LD1RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3122_06 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1LD_0LC1LE_0RF---_1LB1RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3122_07 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1LD_0LC1RG_0RF---_1LB1RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3122_08 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1LD_0LC1RG_0RF---_1LD1RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3122_09 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1LD_0RA1RG_0RF---_1LB1RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_3122_10 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RE1LD_1RB1LC_1LF0RD_1LA0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_1LE1RD_1LB1RC_1RF0LD_1RA0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3122_11 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RF1LD_1LE0RB_0LC0RG_0RD0LA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_1LF1RD_1RE0LB_0RC0LG_0LD0RA_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3122_12 : ~halts (TM_from_str "1RB0LE_0LC0RE_1RF1LD_1LE0RB_0LC1RG_0RD---_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_1LF1RD_1RE0LB_0RC1LG_0LD---_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3122_13 : ~halts (TM_from_str "1RB0LE_0LC0RF_---1RD_1LA0LG_1LD0RA_1RB0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_---1LD_1RA0RG_1RD0LA_1LB0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3122_14 : ~halts (TM_from_str "1RB0LE_0LC0RF_---1RD_1LA0LG_1LD0RA_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LF_---1LD_1RA0RG_1RD0LA_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
