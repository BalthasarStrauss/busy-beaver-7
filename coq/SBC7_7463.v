(* SBC7_7463.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7463) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7463_00 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LG_0RE0LF_1LF1LG_0LA0RA_0RG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RG_0LE0RF_1RF1RG_0RA0LA_0LG1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7463_01 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LG_0RE0LF_1LF1RD_0LA0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RG_0LE0RF_1RF1LD_0RA0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7463_02 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LG_0RE0LF_1LF1RD_0LA0RA_0RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RG_0LE0RF_1RF1LD_0RA0LA_0LG1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7463_03 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LG_0RE0LF_1LF1RD_0LA0RA_0RG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RG_0LE0RF_1RF1LD_0RA0LA_0LG1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7463_04 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LG_0RE0LF_1LF1RG_0LA0RA_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RG_0LE0RF_1RF1LG_0RA0LA_0LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7463_05 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LG_1LE0LG_0RF1RE_1LB1RE_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RG_1RE0RG_0LF1LE_1RB1LE_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7463_06 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LG_1RE0LG_0RF0RC_1LF1RE_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RG_1LE0RG_0LF0LC_1RF1LE_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7463_07 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LG_1RE0LG_0RF0RC_1LG1RE_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RG_1LE0RG_0LF0LC_1RG1LE_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7463_08 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LG_1RE0LG_0RF1RE_1LB1RE_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RG_1LE0RG_0LF1LE_1RB1LE_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7463_09 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1LG_1RE0LG_0RF1RE_1LG1RE_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1RG_1LE0RG_0LF1LE_1RG1LE_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7463_10 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RD_0RE0LF_1LF0LE_0LA1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LD_0LE0RF_1RF0RE_0RA1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7463_11 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RD_0RE0LF_1LF0LG_0LA0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LD_0LE0RF_1RF0RG_0RA0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7463_12 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RD_0RE0LF_1LF0LG_0LA1RE_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LD_0LE0RF_1RF0RG_0RA1LE_1LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7463_13 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RD_0RE0LF_1LF1LG_0LA0RA_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LD_0LE0RF_1RF1RG_0RA0LA_0LG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7463_14 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RD_0RE0LF_1LF1LG_0LA0RA_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD1LD_0LE0RF_1RF1RG_0RA0LA_1LE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
