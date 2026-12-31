(* SBC7_19950.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19950) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_19950_00 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1RB_0LE0RA_1LA1LF_0LA---_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1LB_0RE0LA_1RA1RF_0RA---_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F G [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19950_01 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1RB_0LE0RA_1LA1LF_0LB1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1LB_0RE0LA_1RA1RF_0RB1RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19950_02 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1RB_0LE0RA_1LA1LF_0LB1LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1LB_0RE0LA_1RA1RF_0RB1RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19950_03 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1RB_0LE0RA_1LA1LF_1RE0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1LB_0RE0LA_1RA1RF_1LE0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_19950_04 : ~halts (TM_from_str "1RB1LG_0RC0LD_1RD1RB_0LE1LG_0LA1LF_1LA---_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RD_1LD1LB_0RE1RG_0RA1RF_1RA---_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19950_05 : ~halts (TM_from_str "1RB1LG_0RC0LE_0LD0RG_0RE0LE_1LF0RA_0LA---_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0RD0LG_0LE0RE_1RF0LA_0RA---_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19950_06 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD---_1LE0RF_0LF0LB_0LA1LC_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD---_1RE0LF_0RF0RB_0RA1RC_1RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F A [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19950_07 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD---_1LE0RF_0LF0LB_0LA1LC_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD---_1RE0LF_0RF0RB_0RA1RC_1RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F A [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19950_08 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD---_1LE0RF_0LF0LB_0LA1LC_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD---_1RE0LF_0RF0RB_0RA1RC_1LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F A [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19950_09 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD0LD_0RE1RB_1LF0LF_0LA---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD0RD_0LE1LB_1RF0RF_0RA---_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19950_10 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD0RG_0LE---_1LF0LC_0LA1RB_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD0LG_0RE---_1RF0RC_0RA1LB_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19950_11 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD0RG_1LE---_1LF0LE_0LA1RB_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD0LG_1RE---_1RF0RE_0RA1LB_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G F E [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19950_12 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD1LF_0RE1RB_1LB0LF_0LA---_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD1RF_0LE1LB_1RB0RF_0RA---_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19950_13 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD1LF_0RE1RB_1LB0LF_0LA---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD1RF_0LE1LB_1RB0RF_0RA---_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19950_14 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD1LF_0RE1RB_1LF0LF_0LA---_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD1RF_0LE1LB_1RF0RF_0RA---_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.
