(* SBC7_7573.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7573) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7573_00 : ~halts (TM_from_str "1RB1LC_0RC0LG_0LD1RB_0RE0LF_1LF0RG_0LA---_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_0RD1LB_0LE0RF_1RF0LG_0RA---_1RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7573_01 : ~halts (TM_from_str "1RB1LC_0RC0LG_0LD1RB_0RE0LF_1LF1LB_0LA---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_0RD1LB_0LE0RF_1RF1RB_0RA---_1RD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7573_02 : ~halts (TM_from_str "1RB1LC_0RC0LG_0LD1RD_0RE0LF_1LF1LB_0LA1RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_0RD1LD_0LE0RF_1RF1RB_0RA1LE_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7573_03 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0LD_0RE0RB_1RB1LF_0LA---_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0RD_0LE0LB_1LB1RF_0RA---_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7573_04 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0LD_0RE0RB_1RB1LF_0LA---_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0RD_0LE0LB_1LB1RF_0RA---_0RF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7573_05 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0LE_0LA0RB_0RF---_1LA0LD_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0RE_0RA0LB_0LF---_1RA0RD_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7573_06 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0LE_0LA0RB_0RF---_1LE1RB_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0RE_0RA0LB_0LF---_1RE1LB_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7573_07 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0LE_0LA0RB_0RF---_1RB---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0RE_0RA0LB_0LF---_1LB---_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7573_08 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0LE_0LA0RB_0RF---_1RB0RA_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0RE_0RA0LB_0LF---_1LB0LA_0RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7573_09 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0LE_0LA0RB_1RF---_0LF0RA_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0RE_0RA0LB_1LF---_0RF0LA_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7573_10 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0LE_0LA0RE_1RF0LF_0LG---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0RE_0RA0LE_1LF0RF_0RG---_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7573_11 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0LE_0LA0RF_0RF---_1RB0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0RE_0RA0LF_0LF---_1LB0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7573_12 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0LE_0LA0RF_0RF---_1RB0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0RE_0RA0LF_0LF---_1LB0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7573_13 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0LE_0LA0RF_0RF---_1RB0LG_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0RE_0RA0LF_0LF---_1LB0RG_0RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7573_14 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0LE_0LA0RF_1RF---_0LG0LF_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0RE_0RA0LF_1LF---_0RG0RF_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
