(* SBC7_365.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 365) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_365_00 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RD_0LE1RB_1RB1LF_0LB1LA_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LD_0RE1LB_1LB1RF_0RB1RA_0RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_365_01 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RD_0LE1RB_1RB1LF_0LB1LA_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LD_0RE1LB_1LB1RF_0RB1RA_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_365_02 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RD_0LE1RE_1RB1LF_0LB1LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LD_0RE1LE_1LB1RF_0RB1RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_365_03 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RF_0LE---_1RB1LF_1LG1LA_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LF_0RE---_1LB1RF_1RG1RA_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_365_04 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RF_0LE---_1RB1LF_1LG1LE_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LF_0RE---_1LB1RF_1RG1RE_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_365_05 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RF_0LE0RB_1RB1LC_0LA0RF_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LF_0RE0LB_1LB1RC_0RA0LF_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_365_06 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RF_0LE0RB_1RB1LC_0LA1RB_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LF_0RE0LB_1LB1RC_0RA1LB_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_365_07 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RF_0LE0RB_1RB1LC_0LE0RF_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LF_0RE0LB_1LB1RC_0RE0LF_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_365_08 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RF_0LE1RG_0RF1LC_0LA1LB_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LF_0RE1LG_0LF1RC_0RA1RB_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_365_09 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1LA_0LE---_1RB1LF_0LB1LA_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1RA_0RE---_1LB1RF_0RB1RA_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_365_10 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1LA_0LE---_1RB1LF_0LB1LA_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1RA_0RE---_1LB1RF_0RB1RA_0RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_365_11 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1LA_0LE---_1RB1LF_0LB1LD_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1RA_0RE---_1LB1RF_0RB1RD_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_365_12 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1LA_0LE---_1RB1LF_0LB1LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1RA_0RE---_1LB1RF_0RB1RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_365_13 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1LA_0LE0RB_0LF1LC_0RA1RA_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1RA_0RE0LB_0RF1RC_0LA1LA_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_365_14 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1LA_0LE0RB_0LF1LC_0RA1RA_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1RA_0RE0LB_0RF1RC_0LA1LA_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
