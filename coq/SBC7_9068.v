(* SBC7_9068.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9068) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9068_00 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LD_0LG0RA_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RD_0RG0LA_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9068_01 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LD_0LG0RA_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RD_0RG0LA_1RC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9068_02 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LD_0LG0RA_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RD_0RG0LA_1RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9068_03 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LD_0LG0RA_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RD_0RG0LA_1RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9068_04 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LD_0LG0RA_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RD_0RG0LA_1RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9068_05 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LD_0LG0RA_1LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RD_0RG0LA_1RF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9068_06 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LD_0LG0RA_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RD_0RG0LA_1RF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9068_07 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LD_0LG0RA_1LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RD_0RG0LA_1RG1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9068_08 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LD_0LG0RA_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RD_0RG0LA_1LB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9068_09 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LD_0LG0RA_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RD_0RG0LA_1LB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9068_10 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LD_0LG0RA_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RD_0RG0LA_1LD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9068_11 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LD_0LG0RA_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RD_0RG0LA_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9068_12 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LD_0LG0RA_1RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RD_0RG0LA_1LD1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9068_13 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LD_0LG0RA_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RD_0RG0LA_1LE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9068_14 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1LA_0LA---_0LB1LD_0LG0RA_1RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1RA_0RA---_0RB1RD_0RG0LA_1LE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
