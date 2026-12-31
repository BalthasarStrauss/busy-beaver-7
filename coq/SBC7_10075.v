(* SBC7_10075.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10075) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10075_00 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD0RB_1RE1RD_1LA---_1LG1LB_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD0LB_1LE1LD_1RA---_1RG1RB_1LC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10075_01 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD0RG_1RE1RD_1LA---_1LG1LB_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD0LG_1LE1LD_1RA---_1RG1RB_1LC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_10075_02 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD0LA_0RE0RC_1LF0RB_0LB---_1LD1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=010 d1=110 d1a=1 *)
Lemma sbc7_10075_03 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD0RA_1LE0RE_0LB0LA_0LC0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1LD0LA_1RE0LE_0RB0RA_0RC0RE_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_10075_04 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD0RA_1RE0LB_0LA0RE_1LE1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1LD0LA_1LE0RB_0RA0LE_1RE1RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_10075_05 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD0RB_1LE0RA_0LA0LF_0RB0LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_10075_06 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD0RB_1LE0RA_0LA0LF_1RB0LA_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_10075_07 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD0RB_1LE0RA_0LF0LF_1RB0LA_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=111011 d1a=1 *)
Lemma sbc7_10075_08 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD0RB_1LE0RA_0RF0LF_0LD0LA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_10075_09 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD0RB_1LE0RA_1RA0LF_1RB0LA_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110110 d1=110111 d1a=- *)
Lemma sbc7_10075_10 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD0RB_1LE0RA_1RG0LF_0LD0LA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;0] [1;1;0;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_10075_11 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD0RB_1LE0RA_1RG0LF_1RB0LA_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10075_12 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD0RB_1RE1RD_1LA---_1LG1LB_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1LD0LB_1LE1LD_1RA---_1RG1RB_1LC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10075_13 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD0RG_1RE1RD_1LA---_1LG1LB_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1LD0LG_1LE1LD_1RA---_1RG1RB_1LC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_10075_14 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD1LE_1RE0LB_0LA0RE_1LE1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1LD1RE_1LE0RB_0RA0LE_1RE1RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.
