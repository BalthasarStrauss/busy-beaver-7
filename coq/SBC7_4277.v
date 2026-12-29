(* SBC7_4277.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4277) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_4277_00 : ~halts (TM_from_str "1RB0LG_0LC0RB_1RE1LD_1LB1LG_1RF0LC_1RA0RC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LB_1LE1RD_1RB1RG_1LF0RC_1LA0LC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_4277_01 : ~halts (TM_from_str "1RB0LG_0LC0RB_1RE1LD_1LB1LG_1RF0LC_1RA1LB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LB_1LE1RD_1RB1RG_1LF0RC_1LA1RB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_4277_02 : ~halts (TM_from_str "1RB0LG_0LC0RB_1RG1LD_1RE1LF_1LB1RB_1LA0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LB_1LG1RD_1LE1RF_1RB1LB_1RA0RB_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_4277_03 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RA1RD_1LE0RA_1LA0LF_0RD---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_0LA1LD_1RE0LA_1RA0RF_0LD---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_4277_04 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RA1RD_1LE0RA_1LA0LF_0RD---_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_0LA1LD_1RE0LA_1RA0RF_0LD---_0RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_4277_05 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RA1RD_1LE0RA_1LA1LF_1LA---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_0LA1LD_1RE0LA_1RA1RF_1RA---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_4277_06 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RA1RD_1LE0RA_1LA1LF_1LA---_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_0LA1LD_1RE0LA_1RA1RF_1RA---_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_4277_07 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RA1RD_1LE0RB_1LA0LF_0RD---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_0LA1LD_1RE0LB_1RA0RF_0LD---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_4277_08 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RA1RD_1LE0RB_1LA0LF_0RD---_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_0LA1LD_1RE0LB_1RA0RF_0LD---_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_4277_09 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RA1RD_1LE0RB_1LA0LF_0RD---_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_0LA1LD_1RE0LB_1RA0RF_0LD---_0RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_4277_10 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RA1RD_1LE0RB_1LA1LF_1LA---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_0LA1LD_1RE0LB_1RA1RF_1RA---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_4277_11 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RA1RD_1LE0RF_1LA1LE_0LC---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_0LA1LD_1RE0LF_1RA1RE_0RC---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_4277_12 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RA1RD_1LE0RF_1LA1LE_1RB---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_0LA1LD_1RE0LF_1RA1RE_1LB---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_4277_13 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RA1RD_1LE0RF_1LA1LE_1RB---_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_0LA1LD_1RE0LF_1RA1RE_1LB---_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_4277_14 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RA1RD_1LE0RF_1LA1LE_1RB---_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_0LA1LD_1RE0LF_1RA1RE_1LB---_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
