(* SBC7_6237.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6237) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_6237_00 : ~halts (TM_from_str "1RB0RF_1LC0LA_1RD0LD_1LB1RE_0RC0RF_1RE0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_6237_01 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD1LB_1RE1LA_0LF---_0RD1RG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD1RB_1LE1RA_0RF---_0LD1LG_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_6237_02 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD1LB_1RE1LA_0LF---_0RD1RG_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD1RB_1LE1RA_0RF---_0LD1LG_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_6237_03 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD1LB_1RE1LA_0RA---_0RD1RG_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD1RB_1LE1RA_0LA---_0LD1LG_0RG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_6237_04 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD1LB_1RE1LA_0RA---_0RD1RG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD1RB_1LE1RA_0LA---_0LD1LG_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_6237_05 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD1LB_1RE1LA_0RA---_0RD1RG_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD1RB_1LE1RA_0LA---_0LD1LG_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100011 d1=111011 d1a=111 *)
Lemma sbc7_6237_06 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD1LB_1RE1LA_0RA---_0RD1RG_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD1RB_1LE1RA_0LA---_0LD1LG_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;1] [1;1;1;0;1;1] [1;0;0;1;0;0] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_6237_07 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD1LB_1RE1LA_0RA0LF_0RG0LF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD1RB_1LE1RA_0LA0RF_0LG0RF_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_6237_08 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD1LB_1RE1LA_0RA0LF_0RG1RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD1RB_1LE1RA_0LA0RF_0LG1LE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_6237_09 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD1LB_1RE1LA_0RA0LF_0RG1RE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD1RB_1LE1RA_0LA0RF_0LG1LE_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_6237_10 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD1LB_1RE1LA_0RA0LF_1RG1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD1RB_1LE1RA_0LA0RF_1LG1LE_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_6237_11 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD1LB_1RE1LA_0RA0LF_1RG1RE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD1RB_1LE1RA_0LA0RF_1LG1LE_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_6237_12 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD1LB_1RE1LA_0RA0RA_0RG1RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD1RB_1LE1RA_0LA0LA_0LG1LE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_6237_13 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD1LB_1RE1LA_0RA0RA_0RG1RE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD1RB_1LE1RA_0LA0LA_0LG1LE_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_6237_14 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD1LB_1RE1LA_0RA0RA_1RG1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD1RB_1LE1RA_0LA0LA_1LG1LE_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.
