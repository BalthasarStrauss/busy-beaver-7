(* SBC7_8003.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8003) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8003_00 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD1LA_1LE0RF_0LF0LE_0LA0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD1RA_1RE0LF_0RF0RE_0RA0LG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8003_01 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD1LA_1LE0RF_0LF0LE_0LA1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD1RA_1RE0LF_0RF0RE_0RA1LG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8003_02 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD1LA_1LE0RF_0LF0LE_0LA1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD1RA_1RE0LF_0RF0RE_0RA1LG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8003_03 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD1LA_1LE0RF_0LF0LG_0LA0RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD1RA_1RE0LF_0RF0RG_0RA0LF_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_8003_04 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD1LA_1LE0RF_0LF0LG_0LA1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD1RA_1RE0LF_0RF0RG_0RA1RC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8003_05 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD1LA_1LE0RF_0LF0LG_0LA1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD1RA_1RE0LF_0RF0RG_0RA1LB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_8003_06 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD1LA_1LE0RF_0LF1RG_0LA1LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD1RA_1RE0LF_0RF1LG_0RA1RC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_8003_07 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD1LA_1LE0RF_1LB0LA_0RG1RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD1RA_1RE0LF_1RB0RA_0LG1LB_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_8003_08 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD1LA_1LE0RF_1LB0LA_1RG1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD1RA_1RE0LF_1RB0RA_1LG1LB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_8003_09 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD1LA_1LE0RG_1LB0RF_0LG---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD1RA_1RE0LG_1RB0LF_0RG---_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8003_10 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD1LA_1LE1LB_0LF0RA_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD1RA_1RE1RB_0RF0LA_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_8003_11 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD1LA_1LE1LG_0LF0LB_0LA0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD1RA_1RE1RG_0RF0RB_0RA0LF_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8003_12 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD1LA_1LE1RB_0LF0RA_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD1RA_1RE1LB_0RF0LA_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8003_13 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD1LA_1LE1RB_0LF0RA_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD1RA_1RE1LB_0RF0LA_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8003_14 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD1LA_1LE1RB_0LF0RG_0LA0LE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD1RA_1RE1LB_0RF0LG_0RA0RE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
