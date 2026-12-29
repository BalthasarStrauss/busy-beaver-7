(* SBC7_3960.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3960) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3960_00 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RB0LD_1LE0LF_1LA0LG_0RE---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LB0RD_1RE0RF_1RA0RG_0LE---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3960_01 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RB0LD_1LE1LA_1LA0LG_0RE---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LB0RD_1RE1RA_1RA0RG_0LE---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3960_02 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RD0LD_1LE1LA_1LB0LG_1RA---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LD0RD_1RE1RA_1RB0RG_1LA---_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3960_03 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RD0LD_1LE1LA_1LB0LG_1RC---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LD0RD_1RE1RA_1RB0RG_1LC---_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3960_04 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RD1RC_1LD1RE_---1LF_1LA1LG_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LD1LC_1RD1LE_---1RF_1RA1RG_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3960_05 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RD1RC_1LD1RE_---1LF_1LA1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LD1LC_1RD1LE_---1RF_1RA1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3960_06 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RD1RC_1LE---_1LE1LA_1RB0LG_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LD1LC_1RE---_1RE1RA_1LB0RG_1RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3960_07 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RD1RC_1LE---_1LF---_1LA1LG_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LD1LC_1RE---_1RF---_1RA1RG_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3960_08 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RD1RC_1LE---_1LF---_1LA1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LD1LC_1RE---_1RF---_1RA1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3960_09 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RD1RC_1LE---_1LF0LA_1LA0LG_0RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LD1LC_1RE---_1RF0RA_1RA0RG_0LF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3960_10 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RD1RC_1LE---_1LF0LF_1LA1LG_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LD1LC_1RE---_1RF0RF_1RA1RG_0LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3960_11 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RD1RC_1LE---_1LF0LF_1LA1LG_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LD1LC_1RE---_1RF0RF_1RA1RG_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3960_12 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RD1RC_1LE---_1LF0RA_1LA1LG_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LD1LC_1RE---_1RF0LA_1RA1RG_0LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3960_13 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RD1RC_1LE---_1LF0RA_1LA1LG_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LD1LC_1RE---_1RF0LA_1RA1RG_1LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3960_14 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RD1RC_1LE---_1LF1LA_1LA1LG_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LD1LC_1RE---_1RF1RA_1RA1RG_0LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
