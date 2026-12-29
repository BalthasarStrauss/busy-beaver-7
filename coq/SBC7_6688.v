(* SBC7_6688.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6688) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6688_00 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD1LB_0LE0LF_1RF1RF_0LB---_1RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD1RB_0RE0RF_1LF1LF_0RB---_1LF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6688_01 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD1LB_0LE0LF_1RF1RF_0LB---_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD1RB_0RE0RF_1LF1LF_0RB---_1LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_6688_02 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE0LD_0RB---_0RF0LB_0LC1LA_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RE0RD_0LB---_0LF0RB_0RC1RA_1LB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_6688_03 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE0LD_0RB---_0RF0LB_0LC1LG_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RE0RD_0LB---_0LF0RB_0RC1RG_1LB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_6688_04 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE0LD_0RB---_1RF0LB_0LC0RA_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RE0RD_0LB---_1LF0RB_0RC0LA_1LB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_6688_05 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE0LD_0RB---_1RF0LB_0LC0RA_1RF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RE0RD_0LB---_1LF0RB_0RC0LA_1LF1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_6688_06 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE1LD_1LE---_0RF0LB_0LC1LA_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RE1RD_1RE---_0LF0RB_0RC1RA_1LB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_6688_07 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE1LD_1LE---_0RF0LB_0LD1LA_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RE1RD_1RE---_0LF0RB_0RD1RA_1LB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_6688_08 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE1LD_1LE---_1RF0LB_0LC0RA_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RE1RD_1RE---_1LF0RB_0RC0LA_1LB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_6688_09 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE1LD_1LE---_1RF0LB_0LD0RA_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1RE1RD_1RE---_1LF0RB_0RD0LA_1LB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_6688_10 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE1RD_0LC0RB_0RG0LF_1LC---_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6688_11 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE1RD_0LC0RB_1RD0LF_1LC---_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6688_12 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE1RD_0LC0RB_1RD0LF_1LC---_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_6688_13 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE1RD_1LC0RB_0RG0LF_1LC---_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6688_14 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE1RD_1LC0RB_1RD0LF_1LC---_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
