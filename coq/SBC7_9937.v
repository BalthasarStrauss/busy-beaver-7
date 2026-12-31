(* SBC7_9937.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9937) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9937_00 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LD---_1RE1RG_1LA0RD_0RG1LF_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9937_01 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LD1RB_0LD1RE_0LA---_1LG0RC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_1RD1LB_0RD1LE_0RA---_1RG0LC_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9937_02 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LD1RB_0LD1RE_0LA0LG_1LE0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_1RD1LB_0RD1LE_0RA0RG_1RE0LC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_9937_03 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LD1RB_0RD1LE_0LA0LD_1LD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_1RD1LB_0LD1RE_0RA0RD_1RD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_9937_04 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LD1RB_0RD1LE_0LA0LG_1LD0RC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_1RD1LB_0LD1RE_0RA0RG_1RD0LC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_9937_05 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LD1RB_0RD1LE_0LA0LG_1LD0RC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_1RD1LB_0LD1RE_0RA0RG_1RD0LC_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9937_06 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LD1RC_1RE0RB_0RG0LA_1RC0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9937_07 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LD1RC_1RE0RB_0RG0LA_1RC0LB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9937_08 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LD1RC_1RE0RB_0RG0LA_1RC0LB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9937_09 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LD1RC_1RE0RB_0RG0LA_1RC0LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9937_10 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LD1RC_1RE0RB_1RG0LA_1RC0LB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9937_11 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LD1RC_1RE0RB_1RG0LA_1RC0LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9937_12 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LD1RC_1RE0RB_1RG0LA_1RC0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9937_13 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LD1RC_1RE0RB_1RG0LA_1RC0LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9937_14 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LD1RG_0LE---_1LF0LB_0LA0RB_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
