(* SBC7_5121.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5121) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=111110 d1a=1 *)
Lemma sbc7_5121_00 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD1RF_1LE0RA_1LB0LD_1LG0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD1LF_1RE0LA_1RB0RD_1RG0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [1;1;1;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=011111 d1a=01 *)
Lemma sbc7_5121_01 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD1RF_1LE1LC_1LB0LD_1LG0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD1LF_1RE1RC_1RB0RD_1RG0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;1;1;1;1;1] [0;0;1;0;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5121_02 : ~halts (TM_from_str "1RB0RC_0LA1LG_0LD---_1RE0LE_0RF0LB_1LC1RA_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5121_03 : ~halts (TM_from_str "1RB0RC_0LA1LG_0LD---_1RE0LE_0RF0LE_1LC1RA_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5121_04 : ~halts (TM_from_str "1RB0RC_0LA1LG_0LD---_1RE0LE_0RF0LG_1LC1RA_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5121_05 : ~halts (TM_from_str "1RB0RC_0LA1LG_0LD---_1RE0LE_0RF1LC_1LC1RA_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_5121_06 : ~halts (TM_from_str "1RB0RC_0LA1LG_0RD---_1LE1RA_0LF0LF_1LB0LE_0LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_0LD---_1RE1LA_0RF0RF_1RB0RE_0RE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_5121_07 : ~halts (TM_from_str "1RB0RC_0LA1LG_0RD---_1LE1RA_0LF0LF_1LB0LE_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_0LD---_1RE1LA_0RF0RF_1RB0RE_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_5121_08 : ~halts (TM_from_str "1RB0RC_0LA1LG_0RD---_1LE1RA_0LF0LF_1LB0LE_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_0LD---_1RE1LA_0RF0RF_1RB0RE_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_5121_09 : ~halts (TM_from_str "1RB0RC_0LA1LG_0RD---_1LE1RA_0LF0RA_1LB0LE_0LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_0LD---_1RE1LA_0RF0LA_1RB0RE_0RE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_5121_10 : ~halts (TM_from_str "1RB0RC_0LA1LG_0RD---_1LE1RA_0LF0RA_1LB0LE_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_0LD---_1RE1LA_0RF0LA_1RB0RE_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_5121_11 : ~halts (TM_from_str "1RB0RC_0LA1LG_0RD---_1LE1RA_0LF0RA_1LB0LE_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_0LD---_1RE1LA_0RF0LA_1RB0RE_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_5121_12 : ~halts (TM_from_str "1RB0RC_0LA1LG_0RD---_1LE1RA_0LF0RF_1LB0LE_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_0LD---_1RE1LA_0RF0LF_1RB0RE_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_5121_13 : ~halts (TM_from_str "1RB0RC_0LA1LG_0RD---_1LE1RA_0LF0RG_1LB0LE_0LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_0LD---_1RE1LA_0RF0LG_1RB0RE_0RE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_5121_14 : ~halts (TM_from_str "1RB0RC_0LA1LG_0RD---_1LE1RA_0LF0RG_1LB0LE_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_0LD---_1RE1LA_0RF0LG_1RB0RE_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.
