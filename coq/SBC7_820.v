(* SBC7_820.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 820) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_820_00 : ~halts (TM_from_str "1RB---_1LC1LG_1LA1RD_0RE1RD_1LF1LA_0LB0LF_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RA1LD_0LE1LD_1RF1RA_0RB0RF_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_820_01 : ~halts (TM_from_str "1RB---_1LC1LG_1LA1RD_0RE1RD_1LF1RD_0LB0LF_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RA1LD_0LE1LD_1RF1LD_0RB0RF_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_820_02 : ~halts (TM_from_str "1RB---_1LC1LG_1LA1RD_0RE1RD_1LF1RD_0LB0LF_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RA1LD_0LE1LD_1RF1LD_0RB0RF_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_820_03 : ~halts (TM_from_str "1RB---_1LC1LG_1LA1RD_0RE1RD_1LF1RD_0LB0LF_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RA1LD_0LE1LD_1RF1LD_0RB0RF_0RF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_820_04 : ~halts (TM_from_str "1RB---_1LC1LG_1LA1RD_0RF0LE_1LB0RF_1RG0LG_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RA1LD_0LF0RE_1RB0LF_1LG0RG_1RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_820_05 : ~halts (TM_from_str "1RB---_1LC1LG_1LA1RD_1LF1RE_0RD0LF_0LB0RC_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RA1LD_1RF1LE_0LD0RF_0RB0LC_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_820_06 : ~halts (TM_from_str "1RB---_1LC1LG_1LA1RD_1LF1RE_0RD0RF_0LB0LF_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RA1LD_1RF1LE_0LD0LF_0RB0RF_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_820_07 : ~halts (TM_from_str "1RB---_1LC1LG_1LA1RD_1LF1RE_0RD1LC_0LB0LF_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RA1LD_1RF1LE_0LD1RC_0RB0RF_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_820_08 : ~halts (TM_from_str "1RB---_1LC1LG_1LA1RD_1LF1RE_0RD1RE_0LB0LF_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RA1LD_1RF1LE_0LD1LE_0RB0RF_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_820_09 : ~halts (TM_from_str "1RB---_1LC1LG_1LA1RD_1LF1RE_0RD1RE_0LB0LF_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RA1LD_1RF1LE_0LD1LE_0RB0RF_0RF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_820_10 : ~halts (TM_from_str "1RB---_1LC1LG_1LD0LC_1LE0LA_0LF0RG_1LA1LD_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RD0RC_1RE0RA_0RF0LG_1RA1RD_1LB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_820_11 : ~halts (TM_from_str "1RB---_1LC1LG_1LD0LC_1LE0LA_1LF0RG_1LA0RC_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RD0RC_1RE0RA_1RF0LG_1RA0LC_1LB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_820_12 : ~halts (TM_from_str "1RB---_1LC1LG_1LD0LC_1LE0LG_0LF0RG_1LA1LD_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RD0RC_1RE0RG_0RF0LG_1RA1RD_1LB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_820_13 : ~halts (TM_from_str "1RB---_1LC1LG_1LD0LC_1LE0LG_1LF0RG_1LA0RC_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RD0RC_1RE0RG_1RF0LG_1RA0LC_1LB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_820_14 : ~halts (TM_from_str "1RB---_1LC1LG_1LD1LC_1RE0LB_1LE0RF_1RB1RE_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RD1RC_1LE0RB_1RE0LF_1LB1LE_0LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
