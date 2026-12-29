(* SBC7_3087.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3087) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3087_00 : ~halts (TM_from_str "1RB0LE_0LC---_1LA0RD_1RC1LB_1LF1LD_0RE0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1RA0LD_1LC1RB_1RF1RD_0LE0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3087_01 : ~halts (TM_from_str "1RB0LE_0LC---_1LA0RD_1RC1LB_1LF1RA_1RA0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1RA0LD_1LC1RB_1RF1LA_1LA0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3087_02 : ~halts (TM_from_str "1RB0LE_0LC---_1LD0LB_1RE0RA_1LF0RF_1LG0RG_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1RD0RB_1LE0LA_1RF0LF_1RG0LG_1RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3087_03 : ~halts (TM_from_str "1RB0LE_0LC---_1LD0LC_1RE0RG_0RA0RF_1RD---_0RE1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3087_04 : ~halts (TM_from_str "1RB0LE_0LC---_1LD0LC_1RE1RG_0RA0RF_1RD0RE_1LE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3087_05 : ~halts (TM_from_str "1RB0LE_0LC---_1LD0RB_1LE0RE_0LF1RG_1RG1LB_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1RD0LB_1RE0LE_0RF1LG_1LG1RB_0LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_3087_06 : ~halts (TM_from_str "1RB0LE_0LC---_1LD0RD_1RE1LG_0RF1LG_0LC1RA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1RD0LD_1LE1RG_0LF1RG_0RC1LA_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3087_07 : ~halts (TM_from_str "1RB0LE_0LC---_1LD1LC_1RE0LC_0RA0RF_1RG0LC_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3087_08 : ~halts (TM_from_str "1RB0LE_0LC---_1LD1LD_1LE0RE_0LF1RG_1RG1LB_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1RD1RD_1RE0LE_0RF1LG_1LG1RB_0LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3087_09 : ~halts (TM_from_str "1RB0LE_0LC---_1LE1RD_0RC0RG_0LF0LA_0RA1LG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1RE1LD_0LC0LG_0RF0RA_0LA1RG_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3087_10 : ~halts (TM_from_str "1RB0LE_0LC---_1LE1RD_0RC0RG_0LF0LA_0RA1LG_1RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1RE1LD_0LC0LG_0RF0RA_0LA1RG_1LG1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3087_11 : ~halts (TM_from_str "1RB0LE_0LC---_1LE1RD_0RC1RB_0LF0LA_0RA1LG_1RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1RE1LD_0LC1LB_0RF0RA_0LA1RG_1LG1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3087_12 : ~halts (TM_from_str "1RB0LE_0LC---_1LE1RD_0RC1RD_1LF1LG_1RB1LG_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1RE1LD_0LC1LD_1RF1RG_1LB1RG_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3087_13 : ~halts (TM_from_str "1RB0LE_0LC---_1LE1RD_0RE0LA_0LF0RG_1RG0LG_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_3087_14 : ~halts (TM_from_str "1RB0LE_0LC---_1LF1LD_0LE0RG_1LC1RG_1RG0RE_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.
