(* SBC7_4062.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4062) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4062_00 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LB0LD_1LE0RF_1LF0LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RB0RD_1RE0LF_1RF0RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4062_01 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LB0LD_1LE1RC_1LF0LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RB0RD_1RE1LC_1RF0RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4062_02 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LC0LD_1LE0RA_1LA1LC_1RB1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RC0RD_1RE0LA_1RA1RC_1LB1RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_4062_03 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LC0RD_1RB0LE_1LA---_1LG1RC_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RC0LD_1LB0RE_1RA---_1RG1LC_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_4062_04 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LC0RD_1RB0LE_1LA---_1LG1RC_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RC0LD_1LB0RE_1RA---_1RG1LC_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_4062_05 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LC0RD_1RB0LE_1LA0LG_1LE1RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RC0LD_1LB0RE_1RA0RG_1RE1LC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_4062_06 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LC0RD_1RB0LE_1LA0LG_1LE1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RC0LD_1LB0RE_1RA0RG_1RE1LC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_4062_07 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LC0RD_1RB0LE_1LA1LG_1LE1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RC0LD_1LB0RE_1RA1RG_1RE1LC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_4062_08 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LC0RD_1RB0LE_1LA1RG_1LE1RC_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RC0LD_1LB0RE_1RA1LG_1RE1LC_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_4062_09 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LC0RD_1RB0LE_1LD---_1LG1RC_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RC0LD_1LB0RE_1RD---_1RG1LC_1RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4062_10 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD0LD_1LE0RA_1LF0LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD0RD_1RE0LA_1RF0RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4062_11 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD0LD_1LE0RC_1LF0LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD0RD_1RE0LC_1RF0RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4062_12 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD0LD_1LE0RF_1LF0LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD0RD_1RE0LF_1RF0RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4062_13 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD0LD_1LE1LE_1LF0LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD0RD_1RE1RE_1RF0RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4062_14 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD0LD_1RC1LE_1LF0LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD0RD_1LC1RE_1RF0RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
