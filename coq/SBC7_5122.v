(* SBC7_5122.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5122) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_5122_00 : ~halts (TM_from_str "1RB0RC_0LA1LG_0RD---_1LE1RA_0LF0RG_1LB0LE_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_0LD---_1RE1LA_0RF0LG_1RB0RE_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_5122_01 : ~halts (TM_from_str "1RB0RC_0LA1LG_0RD---_1LE1RA_0LF1LF_1LB0LE_0LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_0LD---_1RE1LA_0RF1RF_1RB0RE_0RE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_5122_02 : ~halts (TM_from_str "1RB0RC_0LA1LG_0RD---_1LE1RA_0LF1LF_1LB0LE_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_0LD---_1RE1LA_0RF1RF_1RB0RE_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_5122_03 : ~halts (TM_from_str "1RB0RC_0LA1LG_0RD---_1LE1RA_0LF1LF_1LB0LE_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_0LD---_1RE1LA_0RF1RF_1RB0RE_0RE1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_5122_04 : ~halts (TM_from_str "1RB0RC_0LA1LG_0RD---_1LE1RA_0LF1LF_1LB0LE_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_0LD---_1RE1LA_0RF1RF_1RB0RE_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_5122_05 : ~halts (TM_from_str "1RB0RC_0LA1LG_0RD---_1LE1RA_0LF1LF_1LB0LE_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_0LD---_1RE1LA_0RF1RF_1RB0RE_1LB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_5122_06 : ~halts (TM_from_str "1RB0RC_0LA1LG_0RD---_1LE1RA_0LF1LF_1LB0LE_1RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_0LD---_1RE1LA_0RF1RF_1RB0RE_1LE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_5122_07 : ~halts (TM_from_str "1RB0RC_0LA1LG_0RD---_1LE1RA_0LF1LF_1LB0LE_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_0LD---_1RE1LA_0RF1RF_1RB0RE_1LE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_5122_08 : ~halts (TM_from_str "1RB0RC_0LA1LG_0RD---_1LE1RA_0LF1LF_1LB0LE_1RE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_0LD---_1RE1LA_0RF1RF_1RB0RE_1LE1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5122_09 : ~halts (TM_from_str "1RB0RC_0LA1LG_0RD---_1RE0LE_0LF0RG_1LD1RF_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5122_10 : ~halts (TM_from_str "1RB0RC_0LA1LG_0RD---_1RE0LE_0LF0RG_1LD1RF_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101111 d1=101101 d1a=1 *)
Lemma sbc7_5122_11 : ~halts (TM_from_str "1RB0RC_0LA1LG_0RD0LF_1RE1RA_1LF---_1LB1LE_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_0LD0RF_1LE1LA_1RF---_1RB1RE_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_5122_12 : ~halts (TM_from_str "1RB0RC_0LA1LG_1LD0RG_0LE1LD_0LF1LD_1RF1RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_5122_13 : ~halts (TM_from_str "1RB0RC_0LA1LG_1LD1RA_1LE0RG_0RE1LF_1LG---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_1RD1LA_1RE0LG_0LE1RF_1RG---_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_5122_14 : ~halts (TM_from_str "1RB0RC_0LA1LG_1LD1RF_1LE0LD_1RA0LC_0RB0RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_1RD1LF_1RE0RD_1LA0RC_0LB0LE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.
