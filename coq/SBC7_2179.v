(* SBC7_2179.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2179) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2179_00 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1LB_0RE0LE_0LA1LF_0RC---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD1RB_0LE0RE_0RA1RF_0LC---_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2179_01 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1LB_0RE0LE_0LA1LF_0RC---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD1RB_0LE0RE_0RA1RF_0LC---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2179_02 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1LB_0RE0LE_0LA1LF_1LA---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD1RB_0LE0RE_0RA1RF_1RA---_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2179_03 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1LB_0RE0LE_0LA1LF_1LA---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD1RB_0LE0RE_0RA1RF_1RA---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2179_04 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1LB_0RE0LE_0LA1LF_1LG---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD1RB_0LE0RE_0RA1RF_1RG---_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2179_05 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1LB_1LE0LF_0RF---_0LA0RG_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD1RB_1RE0RF_0LF---_0RA0LG_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2179_06 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1LB_1LE0LF_0RF---_0LA0RG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD1RB_1RE0RF_0LF---_0RA0LG_1LB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2179_07 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1LB_1LE0LF_0RF---_0LA1LA_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD1RB_1RE0RF_0LF---_0RA1RA_0LF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2179_08 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1LB_1LE0LF_0RF---_0LA1LA_0RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD1RB_1RE0RF_0LF---_0RA1RA_0LF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2179_09 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1LB_1LE0LF_0RF---_0LA1LA_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD1RB_1RE0RF_0LF---_0RA1RA_0LF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2179_10 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1LB_1LE0LF_0RF---_0LA1LA_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD1RB_1RE0RF_0LF---_0RA1RA_1LB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2179_11 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1LB_1LE0LF_0RF---_0LA1LA_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD1RB_1RE0RF_0LF---_0RA1RA_1LB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2179_12 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1LB_1LE0LF_0RF---_0LA1LG_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD1RB_1RE0RF_0LF---_0RA1RG_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2179_13 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1LB_1LE0LF_0RF---_0LA1LG_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD1RB_1RE0RF_0LF---_0RA1RG_1LB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2179_14 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1LB_1LE0LF_0RF---_0LA1LG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD1RB_1RE0RF_0LF---_0RA1RG_1LB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
