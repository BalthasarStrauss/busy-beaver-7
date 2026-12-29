(* SBC7_5132.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5132) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5132_00 : ~halts (TM_from_str "1RB0RC_0LB0LC_1RD1LF_1RE0LA_1LB0LA_0LD0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB0RC_1LD1RF_1LE0RA_1RB0RA_0RD0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5132_01 : ~halts (TM_from_str "1RB0RC_0LB0LC_1RD1LF_1RE0LA_1LB0LA_0LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB0RC_1LD1RF_1LE0RA_1RB0RA_0RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5132_02 : ~halts (TM_from_str "1RB0RC_0LB0LC_1RD1LF_1RE0LA_1LB0LA_0LD0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB0RC_1LD1RF_1LE0RA_1RB0RA_0RD0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5132_03 : ~halts (TM_from_str "1RB0RC_0LB0LC_1RD1LF_1RE0LA_1LB0LA_0LD1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB0RC_1LD1RF_1LE0RA_1RB0RA_0RD1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5132_04 : ~halts (TM_from_str "1RB0RC_0LB0LC_1RD1LF_1RE0LA_1LB0LA_0LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB0RC_1LD1RF_1LE0RA_1RB0RA_0RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5132_05 : ~halts (TM_from_str "1RB0RC_0LB0LC_1RD1LF_1RE0LA_1LB0LA_0LD1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB0RC_1LD1RF_1LE0RA_1RB0RA_0RD1RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5132_06 : ~halts (TM_from_str "1RB0RC_0LB0LC_1RD1LF_1RE1RG_1LB0LA_0LD1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB0RC_1LD1RF_1LE1LG_1RB0RA_0RD1RD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5132_07 : ~halts (TM_from_str "1RB0RC_0LB0LC_1RD1LG_0RE0LA_1LF1LC_0LC---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB0RC_1LD1RG_0LE0RA_1RF1RC_0RC---_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_5132_08 : ~halts (TM_from_str "1RB0RC_0LB0RC_0RD---_1LC1RE_0LF0RG_1LG1RF_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_5132_09 : ~halts (TM_from_str "1RB0RC_0LB0RC_0RD---_1RE0LC_0LF0RG_1LG1RF_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5132_10 : ~halts (TM_from_str "1RB0RC_0LB0RC_0RD---_1RE0LE_0LF0RG_1LD1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_5132_11 : ~halts (TM_from_str "1RB0RC_0LB0RC_0RD---_1RE0LE_0LF0RG_1LG1RF_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_5132_12 : ~halts (TM_from_str "1RB0RC_0LB0RC_0RD---_1RE1RE_0LF0RG_1LG1RF_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_5132_13 : ~halts (TM_from_str "1RB0RC_0LB0RC_0RD---_1RE1RF_0LF0RG_1LG1LC_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_5132_14 : ~halts (TM_from_str "1RB0RC_0LB0RC_0RD---_1RE1RF_0LF0RG_1LG1RF_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.
