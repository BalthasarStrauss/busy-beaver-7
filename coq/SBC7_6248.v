(* SBC7_6248.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6248) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=111100 d1=111111 d1a=111 *)
Lemma sbc7_6248_00 : ~halts (TM_from_str "1RB0RF_1LC0LG_0LF1LD_1LE1LB_1RA1LA_0RE0LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_0RF1RD_1RE1RB_1LA1RA_0LE0RF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111001 d1=111111 d1a=11 *)
Lemma sbc7_6248_01 : ~halts (TM_from_str "1RB0RF_1LC0LG_0LF1LD_1LE1LB_1RA1LA_0RE1RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_0RF1RD_1RE1RB_1LA1RA_0LE1LA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_6248_02 : ~halts (TM_from_str "1RB0RF_1LC0LG_0RD1LD_1LE1LB_1RA1LA_0RE1RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_0LD1RD_1RE1RB_1LA1RA_0LE1LA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111111 d1a=1 *)
Lemma sbc7_6248_03 : ~halts (TM_from_str "1RB0RF_1LC0LG_0RE1LD_1LE1LB_1RA1LA_0RE0LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_0LE1RD_1RE1RB_1LA1RA_0LE0RC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111111 d1a=1 *)
Lemma sbc7_6248_04 : ~halts (TM_from_str "1RB0RF_1LC0LG_0RE1LD_1LE1LB_1RA1LA_0RE0LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_0LE1RD_1RE1RB_1LA1RA_0LE0RF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111111 d1a=1 *)
Lemma sbc7_6248_05 : ~halts (TM_from_str "1RB0RF_1LC0LG_0RE1LD_1LE1LB_1RA1LA_0RE1RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_0LE1RD_1RE1RB_1LA1RA_0LE1LA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_6248_06 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LC1LD_1LE1LB_1RA1LA_0RE0LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_1RC1RD_1RE1RB_1LA1RA_0LE0RF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_6248_07 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LC1LD_1LE1LB_1RA1LA_0RE1RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_1RC1RD_1RE1RB_1LA1RA_0LE1LA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6248_08 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LD0LB_1LE0RF_0RA---_0RG1RF_1LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_1RD0RB_1RE0LF_0LA---_0LG1LF_1RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110011 d1=111111 d1a=1111 *)
Lemma sbc7_6248_09 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LD1LB_1RE1LA_0RA0LF_0RD1RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_1RD1RB_1LE1RA_0LA0RF_0LD1LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_6248_10 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LD1LB_1RE1LA_0RA0RA_0RD0LF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_1RD1RB_1LE1RA_0LA0LA_0LD0RF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6248_11 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LD1LB_1RE1LA_1LC0RA_0RD1RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_1RD1RB_1LE1RA_1RC0LA_0LD1LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6248_12 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LD1LB_1RE1LA_1LC0RA_0RD1RE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_1RD1RB_1LE1RA_1RC0LA_0LD1LE_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_6248_13 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LD1LB_1RE1LA_1LF0RA_0RD0LF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_1RD1RB_1LE1RA_1RF0LA_0LD0RF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=11111 *)
Lemma sbc7_6248_14 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LE1LD_1LB1LB_1RA---_0RB1LA_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RG_1RE1RD_1RB1RB_1LA---_0LB1RA_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1;1] [1;1;1;1] 15000%N. Qed.
