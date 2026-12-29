(* SBC7_3763.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3763) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_3763_00 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD0LE_1LE0RA_1LG0LF_1LC---_0RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD0RE_1RE0LA_1RG0RF_1RC---_0LE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3763_01 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD0LE_1RE0RG_1LA0RC_1LA0LE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3763_02 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD0LE_1RE0RG_1LA0RC_1LA0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3763_03 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD0LF_1RE0RG_1LA0RC_1LA0LE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3763_04 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD0LF_1RE0RG_1LA0RC_1LA0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3763_05 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD0LG_1LE0RA_0RA1LF_1LC---_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD0RG_1RE0LA_0LA1RF_1RC---_1RE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3763_06 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD0LG_1LE0RA_0RA1LF_1LC---_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD0RG_1RE0LA_0LA1RF_1RC---_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3763_07 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD0LG_1LE0RA_0RG1LF_1LC---_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD0RG_1RE0LA_0LG1RF_1RC---_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3763_08 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD0RC_1LE0RC_1LA0LE_1LG---_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD0LC_1RE0LC_1RA0RE_1RG---_1RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3763_09 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD1LE_0RE0LB_1LF0LA_0LC1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD1RE_0LE0RB_1RF0RA_0RC1LG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3763_10 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD1LE_0RE0LB_1LF1RD_0LC1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD1RE_0LE0RB_1RF1LD_0RC1LG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3763_11 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD1LE_0RE0RB_1LF0LA_0LC1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD1RE_0LE0LB_1RF0RA_0RC1LG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3763_12 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD1LE_0RE0RB_1LF0LA_0LC1RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD1RE_0LE0LB_1RF0RA_0RC1LG_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3763_13 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD1LE_0RE0RB_1LF1RD_0LC1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD1RE_0LE0LB_1RF1LD_0RC1LG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3763_14 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD1LG_1LE0RE_1RC0LF_1LA0LD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
