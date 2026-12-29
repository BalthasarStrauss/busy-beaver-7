(* SBC7_213.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 213) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_213_00 : ~halts (TM_from_str "1RB---_0LC1LC_1RE1LD_0LC0RE_0RF0LA_1RB1RG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_213_01 : ~halts (TM_from_str "1RB---_0LC1LD_0LA0RD_1LE0RF_1RD0LB_1RE0RG_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_213_02 : ~halts (TM_from_str "1RB---_0LC1LD_0LA0RD_1LE0RF_1RD0LB_1RE0RG_1LE1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_213_03 : ~halts (TM_from_str "1RB---_0LC1LD_0LF0RD_0RE0LG_1LC0RC_1RD1LA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0RF0LD_0LE0RG_1RC0LC_1LD1RA_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_213_04 : ~halts (TM_from_str "1RB---_0LC1LD_0LF0RD_1RE0LC_0RB0RG_1LD1LF_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0RF0LD_1LE0RC_0LB0LG_1RD1RF_1LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_213_05 : ~halts (TM_from_str "1RB---_0LC1LD_0LF1LA_1LE0RE_0LG1LF_0RD0LE_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0RF1RA_1RE0LE_0RG1RF_0LD0RE_1LF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_213_06 : ~halts (TM_from_str "1RB---_0LC1LD_0LG0RD_0RE0LF_1LA1RG_1LC0RA_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_213_07 : ~halts (TM_from_str "1RB---_0LC1LD_0LG1LA_1LE0RE_0LF0RE_1RG1LC_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0RG1RA_1RE0LE_0RF0LE_1LG1RC_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_213_08 : ~halts (TM_from_str "1RB---_0LC1LD_0RA1LD_1LE0LF_1RF0LB_1LE0RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0LA1RD_1RE0RF_1LF0RB_1RE0LG_1LF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_213_09 : ~halts (TM_from_str "1RB---_0LC1LD_0RD1LC_1RF0LE_1RA0LF_1LG0RG_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0LD1RC_1LF0RE_1LA0RF_1RG0LG_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_213_10 : ~halts (TM_from_str "1RB---_0LC1LD_0RF0RD_1LE1RC_1LB1LF_1LG1LA_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0LF0LD_1RE1LC_1RB1RF_1RG1RA_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_213_11 : ~halts (TM_from_str "1RB---_0LC1LD_0RG1LA_0LF0RE_0LF0LD_1RC1LB_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0LG1RA_0RF0LE_0RF0RD_1LC1RB_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_213_12 : ~halts (TM_from_str "1RB---_0LC1LD_0RG1LA_0LF0RE_0LF0LD_1RC1LB_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0LG1RA_0RF0LE_0RF0RD_1LC1RB_1RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_213_13 : ~halts (TM_from_str "1RB---_0LC1LD_0RG1LA_0LF0RE_0LF0LE_1RC1LB_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0LG1RA_0RF0LE_0RF0RE_1LC1RB_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_213_14 : ~halts (TM_from_str "1RB---_0LC1LD_0RG1LA_0LF0RE_0RB0LD_1RC1LB_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0LG1RA_0RF0LE_0LB0RD_1LC1RB_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
