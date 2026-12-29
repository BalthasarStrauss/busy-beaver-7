(* SBC7_7425.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7425) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7425_00 : ~halts (TM_from_str "1RB1LC_0LC---_1LE1RD_0RC0LG_0RF0RD_0LA1LF_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RE1LD_0LC0RG_0LF0LD_0RA1RF_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7425_01 : ~halts (TM_from_str "1RB1LC_0LC---_1LE1RD_0RC1LF_0LA0RG_0LE0RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RE1LD_0LC1RF_0RA0LG_0RE0LC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7425_02 : ~halts (TM_from_str "1RB1LC_0LC---_1LE1RD_0RC1LF_0LA1RF_---0LG_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RE1LD_0LC1RF_0RA1LF_---0RG_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7425_03 : ~halts (TM_from_str "1RB1LC_0LC---_1LE1RD_0RC1RF_0LA0LG_0LE0LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RE1LD_0LC1LF_0RA0RG_0RE0RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7425_04 : ~halts (TM_from_str "1RB1LC_0LC---_1LE1RD_0RC1RF_0LA0LG_0LE0LG_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RE1LD_0LC1LF_0RA0RG_0RE0RG_0LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7425_05 : ~halts (TM_from_str "1RB1LC_0LC---_1LE1RD_0RC1RF_0LA0LG_0LE1LC_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RE1LD_0LC1LF_0RA0RG_0RE1RC_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7425_06 : ~halts (TM_from_str "1RB1LC_0LC---_1LE1RD_0RC1RF_0LA0LG_0LE1LC_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RE1LD_0LC1LF_0RA0RG_0RE1RC_0LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7425_07 : ~halts (TM_from_str "1RB1LC_0LC---_1LE1RD_0RC1RF_0LA0LG_0LE1RE_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RE1LD_0LC1LF_0RA0RG_0RE1LE_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7425_08 : ~halts (TM_from_str "1RB1LC_0LC---_1LE1RD_0RC1RF_0LA0LG_0LE1RE_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RE1LD_0LC1LF_0RA0RG_0RE1LE_0LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7425_09 : ~halts (TM_from_str "1RB1LC_0LC---_1LE1RD_0RC1RF_0LA0LG_0LE1RF_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RE1LD_0LC1LF_0RA0RG_0RE1LF_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7425_10 : ~halts (TM_from_str "1RB1LC_0LC---_1LE1RD_0RC1RF_0LA0LG_0LE1RF_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RE1LD_0LC1LF_0RA0RG_0RE1LF_0LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7425_11 : ~halts (TM_from_str "1RB1LC_0LC---_1LE1RD_0RC1RF_0LA0LG_0LE1RG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RE1LD_0LC1LF_0RA0RG_0RE1LG_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7425_12 : ~halts (TM_from_str "1RB1LC_0LC---_1LE1RD_0RC1RF_0LA0LG_0LF0LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RE1LD_0LC1LF_0RA0RG_0RF0RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_7425_13 : ~halts (TM_from_str "1RB1LC_0LC---_1LF1LD_0RE0RF_1RA0LC_0RG0LA_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_7425_14 : ~halts (TM_from_str "1RB1LC_0LC---_1LF1LD_0RE0RF_1RB0LC_0RG0LA_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
