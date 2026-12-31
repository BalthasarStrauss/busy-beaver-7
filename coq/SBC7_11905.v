(* SBC7_11905.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11905) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11905_00 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RD1LB_0RE1RF_---1LC_0RA0RG_1LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11905_01 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RD1LB_0RE1RF_---1LC_0RA0RG_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11905_02 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RD1LB_1RE1LF_---1RF_0RA0RG_0LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11905_03 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RD1LB_1RE1LF_---1RF_0RA0RG_1LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11905_04 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RD1LB_1RE1LF_---1RF_0RA0RG_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11905_05 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RD1LB_1RE1RF_---1RF_0RA0RG_0LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11905_06 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RD1LB_1RE1RF_---1RF_0RA0RG_1LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11905_07 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RD1LB_1RE1RF_---1RF_0RA0RG_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11905_08 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_0LC1LC_1RA---_1RC0RG_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11905_09 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB0LG_0RA---_0LG1RD_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB0RG_0LA---_0RG1LD_0LD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11905_10 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB0LG_0RA---_1LF1RD_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB0RG_0LA---_1RF1LD_0LD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11905_11 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB0LG_0RA---_1LF1RD_0RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB0RG_0LA---_1RF1LD_0LE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11905_12 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB0RC_0RA---_0LD0RG_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB0LC_0LA---_0RD0LG_1RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11905_13 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB0RC_0RA---_0LD0RG_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB0LC_0LA---_0RD0LG_1RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11905_14 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RE0LD_1LB0RC_0RA---_0LD0RG_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RB_1LE0RD_1RB0LC_0LA---_0RD0LG_1RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.
