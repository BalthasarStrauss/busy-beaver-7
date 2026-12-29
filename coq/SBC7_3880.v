(* SBC7_3880.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3880) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3880_00 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RC_1LE0RA_1RC1LF_0LD1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0LC_1RE0LA_1LC1RF_0RD1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3880_01 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RE_1LE0RA_0RG1LF_0LD1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0LE_1RE0LA_0LG1RF_0RD1RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3880_02 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RF_1LE0RA_0RG1LF_0LD1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0LF_1RE0LA_0LG1RF_0RD1RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3880_03 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RF_1LE0RA_1LG1LF_0LD---_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0LF_1RE0LA_1RG1RF_0RD---_1RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3880_04 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RF_1LE0RA_1LG1LF_0LD---_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0LF_1RE0LA_1RG1RF_0RD---_1RC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3880_05 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RF_1LE0RA_1RG1LF_0LD1LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0LF_1RE0LA_1LG1RF_0RD1RB_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3880_06 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RG_1LB0LE_1LA1RB_0LB0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0LG_1RB0RE_1RA1LB_0RB0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3880_07 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RG_1LB0RC_1LA1RB_0LB0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0LG_1RB0LC_1RA1LB_0RB0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3880_08 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RG_1LD0LE_1LA1RB_0LB0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0LG_1RD0RE_1RA1LB_0RB0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3880_09 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RG_1LE0RA_0RG1LF_0LD0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0LG_1RE0LA_0LG1RF_0RD0LC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3880_10 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RG_1LE0RA_1RC1LF_0LD0LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0LG_1RE0LA_1LC1RF_0RD0RB_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3880_11 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RG_1LE0RA_1RF1LF_0LD0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0LG_1RE0LA_1LF1RF_0RD0LC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3880_12 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RG_1LE0RA_1RF1LF_0LD0RC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0LG_1RE0LA_1LF1RF_0RD0LC_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_3880_13 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD1LC_1LB0RB_1LA1RE_0LD1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD1RC_1RB0LB_1RA1LE_0RD1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3880_14 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD1LC_1LE0RA_1LG1LF_0LD---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD1RC_1RE0LA_1RG1RF_0RD---_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
