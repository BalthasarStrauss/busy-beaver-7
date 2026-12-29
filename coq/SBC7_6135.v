(* SBC7_6135.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6135) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6135_00 : ~halts (TM_from_str "1RB0RF_0LC0RE_1RF1RD_1LB1RC_1LB0LE_0RD1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6135_01 : ~halts (TM_from_str "1RB0RF_0LC0RE_1RF1RD_1LB1RC_1RG0LD_0RD0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6135_02 : ~halts (TM_from_str "1RB0RF_0LC0RE_1RG1RD_1LB1RC_---0LF_1LB0RG_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_6135_03 : ~halts (TM_from_str "1RB0RF_0LC0RF_0LA1LD_1LE0RF_0LF0LB_1RG0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LF_0RA1RD_1RE0LF_0RF0RB_1LG0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_6135_04 : ~halts (TM_from_str "1RB0RF_0LC0RF_0LA1LD_1LE1LG_0LF0LB_1RG0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LF_0RA1RD_1RE1RG_0RF0RB_1LG0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_6135_05 : ~halts (TM_from_str "1RB0RF_0LC0RF_0LA1LD_1LE1RC_0LF0LB_1RG0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LF_0RA1RD_1RE1LC_0RF0RB_1LG0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_6135_06 : ~halts (TM_from_str "1RB0RF_0LC0RF_0LB1LD_1LE0RF_0LF0LB_1RG0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LF_0RB1RD_1RE0LF_0RF0RB_1LG0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_6135_07 : ~halts (TM_from_str "1RB0RF_0LC0RF_0LB1LD_1LE1LG_0LF0LB_1RG0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LF_0RB1RD_1RE1RG_0RF0RB_1LG0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_6135_08 : ~halts (TM_from_str "1RB0RF_0LC0RF_0LB1LD_1LE1RC_0LF0LB_1RG0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LF_0RB1RD_1RE1LC_0RF0RB_1LG0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6135_09 : ~halts (TM_from_str "1RB0RF_0LC0RF_0LD0RC_1RE1LE_1LA1LG_1LC0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LF_0RD0LC_1LE1RE_1RA1RG_1RC0LE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_6135_10 : ~halts (TM_from_str "1RB0RF_0LC0RF_0LD1LD_1LE0RF_0LF0LB_1RG0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LF_0RD1RD_1RE0LF_0RF0RB_1LG0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_6135_11 : ~halts (TM_from_str "1RB0RF_0LC0RF_0LD1LD_1LE1LG_0LF0LB_1RG0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LF_0RD1RD_1RE1RG_0RF0RB_1LG0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_6135_12 : ~halts (TM_from_str "1RB0RF_0LC0RF_0RE1LD_1LE0RF_0LF0LB_1RG0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LF_0LE1RD_1RE0LF_0RF0RB_1LG0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6135_13 : ~halts (TM_from_str "1RB0RF_0LC0RF_0RF0LD_0LE---_1RC1LB_1LD1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LF_0LF0RD_0RE---_1LC1RB_1RD1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6135_14 : ~halts (TM_from_str "1RB0RF_0LC0RF_1LA0LD_1LE---_0RB0LG_1RG1LB_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
