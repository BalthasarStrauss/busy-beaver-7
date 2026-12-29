(* SBC7_7427.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7427) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7427_00 : ~halts (TM_from_str "1RB1LC_0LC---_1LF1RD_0RE0RB_0RC0LD_0LG0LD_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RF1LD_0LE0LB_0LC0RD_0RG0RD_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7427_01 : ~halts (TM_from_str "1RB1LC_0LC---_1LF1RD_0RE0RB_0RC0LD_0LG0RC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RF1LD_0LE0LB_0LC0RD_0RG0LC_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_7427_02 : ~halts (TM_from_str "1RB1LC_0LC---_1LF1RD_0RE0RB_0RC0LF_0LG0LD_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RF1LD_0LE0LB_0LC0RF_0RG0RD_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_7427_03 : ~halts (TM_from_str "1RB1LC_0LC---_1LF1RD_0RE0RB_0RC0LF_0LG0LD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RF1LD_0LE0LB_0LC0RF_0RG0RD_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_7427_04 : ~halts (TM_from_str "1RB1LC_0LC---_1LF1RD_0RE0RB_0RC0LF_0LG0RC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RF1LD_0LE0LB_0LC0RF_0RG0LC_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_7427_05 : ~halts (TM_from_str "1RB1LC_0LC---_1LF1RD_0RE0RB_0RC0LF_0LG0RC_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RF1LD_0LE0LB_0LC0RF_0RG0LC_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_7427_06 : ~halts (TM_from_str "1RB1LC_0LC---_1LF1RD_0RE0RB_0RC0LF_0LG0RC_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RF1LD_0LE0LB_0LC0RF_0RG0LC_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7427_07 : ~halts (TM_from_str "1RB1LC_0LC---_1LF1RD_0RE0RB_0RC0RC_0LG0RC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RF1LD_0LE0LB_0LC0LC_0RG0LC_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7427_08 : ~halts (TM_from_str "1RB1LC_0LC---_1LF1RD_0RE0RB_0RC1LE_0LG0LD_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RF1LD_0LE0LB_0LC1RE_0RG0RD_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7427_09 : ~halts (TM_from_str "1RB1LC_0LC---_1LF1RD_0RE0RB_0RC1LE_0LG0RC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RF1LD_0LE0LB_0LC1RE_0RG0LC_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7427_10 : ~halts (TM_from_str "1RB1LC_0LC---_1LF1RD_0RE0RB_0RC1LE_0LG0RE_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RF1LD_0LE0LB_0LC1RE_0RG0LE_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7427_11 : ~halts (TM_from_str "1RB1LC_0LC---_1LF1RD_0RE0RB_0RC1RA_0LG0LD_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RF1LD_0LE0LB_0LC1LA_0RG0RD_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7427_12 : ~halts (TM_from_str "1RB1LC_0LC---_1LF1RD_0RE0RB_0RC1RA_0LG0RC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RF1LD_0LE0LB_0LC1LA_0RG0LC_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7427_13 : ~halts (TM_from_str "1RB1LC_0LC---_1LF1RD_0RE0RB_0RC1RD_0LG0LD_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RF1LD_0LE0LB_0LC1LD_0RG0RD_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7427_14 : ~halts (TM_from_str "1RB1LC_0LC---_1LF1RD_0RE0RB_0RC1RD_0LG0RC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RF1LD_0LE0LB_0LC1LD_0RG0LC_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
