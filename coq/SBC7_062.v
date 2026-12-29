(* SBC7_062.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 62) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_062_00 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_1LB0RC_1LF1LC_1LD0LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_1RB0LC_1RF1RC_1RD0RG_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_062_01 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LC_1LB0RC_1LF0RF_1RD0LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RC_1RB0LC_1RF0LF_1LD0RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_062_02 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LF_1LB0RG_1LC0LA_0LB1RD_1RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RF_1RB0LG_1RC0RA_0RB1LD_1LD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_062_03 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LF_1LB1RG_1LC0RC_0LB1LA_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RF_1RB1LG_1RC0LC_0RB1RA_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_062_04 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LG_1LB0RG_1LF0LA_1LC1LB_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RG_1RB0LG_1RF0RA_1RC1RB_0RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_062_05 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0RA_1LB0RG_1LF0RF_1RC0LG_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0LA_1RB0LG_1RF0LF_1LC0RG_0RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_062_06 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0RE_1LB1LC_1LF0LA_1RB1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0LE_1RB1RC_1RF0RA_1LB1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_062_07 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1LC_1LB0RB_1LF0LD_1RG1LA_0RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD1RC_1RB0LB_1RF0RD_1LG1RA_0LF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_062_08 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1LC_1LB0RB_1LF0RF_0LG1LA_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD1RC_1RB0LB_1RF0LF_0RG1RA_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_062_09 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1LC_1LB0RC_1LF0RG_1LB0LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD1RC_1RB0LC_1RF0LG_1RB0RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_062_10 : ~halts (TM_from_str "1RB---_0RC0LF_0LD1LA_0RE1LD_1LF0LF_0LG0RA_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_0RD1RA_0LE1RD_1RF0RF_0RG0LA_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_062_11 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RD_0LE0RE_1RB1LF_0LG0RA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LD_0RE0LE_1LB1RF_0RG0LA_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_062_12 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LA_0LE0RG_0RF1LC_0LA0RA_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RA_0RE0LG_0LF1RC_0RA0LA_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_062_13 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LA_0LE0RG_1RB1LC_---0RA_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RA_0RE0LG_1LB1RC_---0LA_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_062_14 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LA_0LE0RG_1RB1LC_0LE0RE_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RA_0RE0LG_1LB1RC_0RE0LE_0RF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
