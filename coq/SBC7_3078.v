(* SBC7_3078.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3078) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3078_00 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1LB_1LA0RC_1LF---_1RB0LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD1RB_1RA0LC_1RF---_1LB0RG_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3078_01 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1LB_1LA0RC_1LF---_1RB0LG_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD1RB_1RA0LC_1RF---_1LB0RG_0RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3078_02 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1LB_1LA0RC_1LF---_1RD0LG_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD1RB_1RA0LC_1RF---_1LD0RG_0RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3078_03 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1LB_1LA1RC_1LD1LF_---0LG_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD1RB_1RA1LC_1RD1RF_---0RG_1LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3078_04 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1LG_1LA0RF_1LA0LD_1RC0LD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3078_05 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1LG_1LA0RF_1LA0LD_1RC0LE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3078_06 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1LG_1LA0RF_1LA0LE_1RC0LD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3078_07 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1LG_1LA0RF_1LA0LE_1RC0LE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3078_08 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1LG_1LE0RF_1LA0LE_1RC0LD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3078_09 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1LG_1LE0RF_1LA0LE_1RC0LE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_3078_10 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1RA_1LA0RC_1LF1LD_1LG1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD1LA_1RA0LC_1RF1RD_1RG1RD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_3078_11 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1RA_1LA0RC_1LF1LD_1LG1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD1LA_1RA0LC_1RF1RD_1RG1RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_3078_12 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1RA_1LA0RC_1LF1LD_1LG1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD1LA_1RA0LC_1RF1RD_1RG1RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_3078_13 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1RA_1LA0RC_1LF1LD_1LG1LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD1LA_1RA0LC_1RF1RD_1RG1RD_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3078_14 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1RB_1LD1LE_1LF0LG_1LA0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD1LB_1RD1RE_1RF0RG_1RA0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
