(* SBC7_7471.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7471) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_7471_00 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1LF_0LA0RD_0LG0LB_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1RF_0RA0LD_0RG0RB_1RF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_7471_01 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1LF_0LA0RD_0LG0LB_1LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1RF_0RA0LD_0RG0RB_1RF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_7471_02 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1LF_0LA0RD_0LG1LB_1LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1RF_0RA0LD_0RG1RB_1RF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7471_03 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1LF_0LA1RB_0RF0RG_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1RF_0RA1LB_0LF0LG_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7471_04 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1LF_0LA1RB_0RF1RG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1RF_0RA1LB_0LF1LG_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7471_05 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1LF_0LA1RB_0RG0LD_1RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1RF_0RA1LB_0LG0RD_1LG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7471_06 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1LF_0LA1RB_0RG0LE_1RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1RF_0RA1LB_0LG0RE_1LG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7471_07 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1LF_0LA1RB_0RG0LF_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1RF_0RA1LB_0LG0RF_0RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7471_08 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1RE_0LA0LF_0RG1LF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1LE_0RA0RF_0LG1RF_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7471_09 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1RE_0LA0LF_1LG0LD_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1LE_0RA0RF_1RG0RD_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7471_10 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1RE_0LG0LF_0RA0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1LE_0RG0RF_0LA0RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7471_11 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1RE_0LG0LF_0RA0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1LE_0RG0RF_0LA0RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7471_12 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1RE_0LG0LF_0RG0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1LE_0RG0RF_0LG0RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7471_13 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1RE_0LG0LF_1LG0LD_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1LE_0RG0RF_1RG0RD_0LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7471_14 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RE_0LA1RE_1LF0LF_0RG0LD_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LE_0RA1LE_1RF0RF_0LG0RD_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
