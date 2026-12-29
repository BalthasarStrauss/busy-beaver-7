(* SBC7_3728.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3728) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3728_00 : ~halts (TM_from_str "1RB0LE_1RC1LF_0LD---_0LB1RE_0RF0LG_1LG0RD_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0RD---_0RB1LE_0LF0RG_1RG0LD_0RB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3728_01 : ~halts (TM_from_str "1RB0LE_1RC1LF_0LD0RG_0LF0RE_1LA0LD_0RB0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0RD0LG_0RF0LE_1RA0RD_0LB0RA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_3728_02 : ~halts (TM_from_str "1RB0LE_1RC1LF_0LD1RG_0LA1RE_1LD0RF_1LD0RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3728_03 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD---_1LE0RE_0LB0RC_0LG1RA_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD---_1RE0LE_0RB0LC_0RG1LA_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3728_04 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD---_1LE0RE_0LB1LC_0LG0LC_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD---_1RE0LE_0RB1RC_0RG0RC_0LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3728_05 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD---_1LE0RE_0LB1LC_0LG1LE_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD---_1RE0LE_0RB1RC_0RG1RE_0LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3728_06 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD---_1LE0RE_0LB1RC_0LG0LC_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD---_1RE0LE_0RB1LC_0RG0RC_0LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3728_07 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD---_1LE0RE_0LB1RG_1LE0LC_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD---_1RE0LE_0RB1LG_1RE0RC_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3728_08 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD---_1LE0RE_0LB1RG_1LE1LC_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD---_1RE0LE_0RB1LG_1RE1RC_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3728_09 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD---_1LE0RE_0LB1RG_1LE1LC_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD---_1RE0LE_0RB1LG_1RE1RC_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3728_10 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD---_1LE0RE_0LB1RG_1LE1LG_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD---_1RE0LE_0RB1LG_1RE1RG_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3728_11 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD0LA_1LE0RE_0LB0LG_1LE0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD0RA_1RE0LE_0RB0RG_1RE0RC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3728_12 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD0LA_1LE0RE_0LB1RC_1LE0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD0RA_1RE0LE_0RB1LC_1RE0RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3728_13 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD0LA_1LE0RE_0LB1RC_1LE1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD0RA_1RE0LE_0RB1LC_1RE1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3728_14 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD0LA_1LE0RG_0LB---_1LG0RD_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD0RA_1RE0LG_0RB---_1RG0LD_0RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
