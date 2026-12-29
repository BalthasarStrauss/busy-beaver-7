(* SBC7_3354.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3354) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3354_00 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1RA_1RE0RF_1LA1LE_1RG0RB_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3354_01 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1RA_1RE0RG_1LA1LF_1LA---_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3354_02 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1RA_1RE0RG_1LA1LF_1LA---_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_3354_03 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1RC_1LA0LG_1LF0RA_0LA1LD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD1LC_1RA0RG_1RF0LA_0RA1RD_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3354_04 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1RC_1LA0RC_1LF0RA_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD1LC_1RA0LC_1RF0LA_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3354_05 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1RC_1LA0RG_1LF0RA_0LA0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD1LC_1RA0LG_1RF0LA_0RA0RF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3354_06 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1RC_1LA0RG_1LF0RA_0LA0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD1LC_1RA0LG_1RF0LA_0RA0RF_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_3354_07 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1RC_1LA1LF_1LD1LD_0LA0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD1LC_1RA1RF_1RD1RD_0RA0RG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3354_08 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1RD_1RE0RF_1LA1LE_0RG1RA_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3354_09 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1RD_1RE0RG_1LA0LF_0LD0RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3354_10 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1RD_1RE0RG_1LA0LF_1LA0RE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3354_11 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1RD_1RE0RG_1LA0LF_1LA0RF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3354_12 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1RD_1RE0RG_1LA0LF_1LA1RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3354_13 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1RD_1RE0RG_1LA1LF_0RA1RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3354_14 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1RE_0LE0RG_1LA1LF_0LC---_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
