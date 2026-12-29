(* SBC7_2159.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2159) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2159_00 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LA_0LE0LG_1LB---_1RB1RF_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RA_0RE0RG_1RB---_1LB1LF_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2159_01 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LA_0LE0LG_1LB---_1RB1RF_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RA_0RE0RG_1RB---_1LB1LF_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_2159_02 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LA_0RE1LB_1RB1LA_1RG0LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RA_0LE1RB_1LB1RA_1LG0RA_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_2159_03 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LA_0RE1LB_1RB1LA_1RG0LE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RA_0LE1RB_1LB1RA_1LG0RE_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_2159_04 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LA_0RE1LB_1RB1LE_1RG0LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RA_0LE1RB_1LB1RE_1LG0RA_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_2159_05 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LA_0RE1LB_1RB1LE_1RG0LE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RA_0LE1RB_1LB1RE_1LG0RE_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_2159_06 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LA_1LE---_1LB1RE_0LG0RG_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RA_1RE---_1RB1LE_0RG0LG_0LC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_2159_07 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LA_1LE---_1LB1RE_1LD0RG_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RA_1RE---_1RB1LE_1RD0LG_0LC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2159_08 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LA_1LE0LG_0LB---_1RB0RE_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RA_1RE0RG_0RB---_1LB0LE_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2159_09 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LA_1LE0LG_0LB---_1RB1LF_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RA_1RE0RG_0RB---_1LB1RF_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2159_10 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LB_0LE0LG_0RB---_0RG1RA_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RB_0RE0RG_0LB---_0LG1LA_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2159_11 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LB_0LE0LG_0RB---_0RG1RA_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RB_0RE0RG_0LB---_0LG1LA_0RA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2159_12 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LB_0LE0LG_0RB---_0RG1RF_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RB_0RE0RG_0LB---_0LG1LF_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2159_13 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LB_0LE0LG_0RB---_0RG1RF_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RB_0RE0RG_0LB---_0LG1LF_0RA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2159_14 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LB_0LE0LG_0RB---_1RB1RA_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RB_0RE0RG_0LB---_1LB1LA_0RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
