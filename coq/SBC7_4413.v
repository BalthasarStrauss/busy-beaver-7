(* SBC7_4413.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4413) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4413_00 : ~halts (TM_from_str "1RB0LG_1LC0LG_0LA0LD_1LE1LC_1LF1RA_1RA---_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RG_0RA0RD_1RE1RC_1RF1LA_1LA---_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4413_01 : ~halts (TM_from_str "1RB0LG_1LC0LG_0LA0LD_1LE1LC_1LF1RB_1RA---_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RG_0RA0RD_1RE1RC_1RF1LB_1LA---_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4413_02 : ~halts (TM_from_str "1RB0LG_1LC0LG_0LC0LD_1RE1LF_0RF---_0LA1RA_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RG_0RC0RD_1LE1RF_0LF---_0RA1LA_1LC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_4413_03 : ~halts (TM_from_str "1RB0LG_1LC0LG_0LC1LD_1RE1LF_---0RF_0LA1RA_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RG_0RC1RD_1LE1RF_---0LF_0RA1LA_1LC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4413_04 : ~halts (TM_from_str "1RB0LG_1LC0LG_0LE0RD_0LA1LE_0LF---_1RA1LD_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RG_0RE0LD_0RA1RE_0RF---_1LA1RD_0LC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4413_05 : ~halts (TM_from_str "1RB0LG_1LC0LG_0LF0RD_0LA0LE_0RB---_1RA1LD_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RG_0RF0LD_0RA0RE_0LB---_1LA1RD_0RF0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4413_06 : ~halts (TM_from_str "1RB0LG_1LC0LG_0RA0LD_0LE---_1LF0RC_1RE0LB_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RG_0LA0RD_0RE---_1RF0LC_1LE0RB_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4413_07 : ~halts (TM_from_str "1RB0LG_1LC0LG_0RE0LD_1RC1LE_0LA1LF_1RA---_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RG_0LE0RD_1LC1RE_0RA1RF_1LA---_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4413_08 : ~halts (TM_from_str "1RB0LG_1LC0LG_1LE0RD_0LF0RC_1LD1RA_1RA1LB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RG_1RE0LD_0RF0LC_1RD1LA_1LA1RB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4413_09 : ~halts (TM_from_str "1RB0LG_1LC0LG_1RA0RD_0LA1LE_0LF---_1RA1LD_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RG_1LA0LD_0RA1RE_0RF---_1LA1RD_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4413_10 : ~halts (TM_from_str "1RB0LG_1LC0LG_1RD1LC_1LE0RE_0RC0LF_1LA---_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RG_1LD1RC_1RE0LE_0LC0RF_1RA---_0RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4413_11 : ~halts (TM_from_str "1RB0LG_1LC0LG_1RE0LD_1LB1RF_1LA0RD_0LF0RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RG_1LE0RD_1RB1LF_1RA0LD_0RF0LC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4413_12 : ~halts (TM_from_str "1RB0LG_1LC0LG_1RE0LD_1RE1LF_0RF---_0LA1RA_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RG_1LE0RD_1LE1RF_0LF---_0RA1LA_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_4413_13 : ~halts (TM_from_str "1RB0LG_1LC0LG_1RE1LD_1RE1LF_---0RF_0LA1RA_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RG_1LE1RD_1LE1RF_---0LF_0RA1LA_1RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4413_14 : ~halts (TM_from_str "1RB0LG_1LC0RA_---0LD_1RE1LB_1RF0LC_0RA1RB_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_---0RD_1LE1RB_1LF0RC_0LA1LB_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;1;1;1;1] [1] [1;0;0] 15000%N. Qed.
