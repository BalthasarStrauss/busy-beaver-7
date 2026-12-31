(* SBC7_9880.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9880) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9880_00 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0LE---_1RB1LF_0LG0RC_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD1LB_0RE---_1LB1RF_0RG0LC_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9880_01 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0LE---_1RB1LF_0LG1LG_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD1LB_0RE---_1LB1RF_0RG1RG_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9880_02 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0LE---_1RD1LF_0LG1LG_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD1LB_0RE---_1LD1RF_0RG1RG_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9880_03 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0RD1LE_0LA---_0LG0RC_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD1LB_0LD1RE_0RA---_0RG0LC_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9880_04 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RC_0LE0LG_0RC1LF_0LA---_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9880_05 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RC_0LE0LG_0RC1RF_0LA---_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9880_06 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RG_0LE---_1LA0LE_1LG1LB_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9880_07 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RG_0LE---_1LF0LC_0LA0RE_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9880_08 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RG_0LE---_1RF0LC_0LA0RE_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9880_09 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RG_0LE---_1RF0LC_0LA0RE_0RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9880_10 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RG_0LE---_1RF0LC_0LA0RE_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9880_11 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RG_0LE---_1RF0LC_0LA0RE_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9880_12 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RG_0LE---_1RF0LC_0LA0RG_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9880_13 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RG_0LE---_1RF1LD_0LA1LB_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9880_14 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD1RG_0LE0RG_1LD1LF_0LA---_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
