(* SBC7_2847.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2847) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2847_00 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD0RA_1LE1LD_0LF0LB_0LG1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD0LA_1RE1RD_0RF0RB_0RG1LB_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2847_01 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD0RA_1LE1LD_0LF0LB_1LG0RE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD0LA_1RE1RD_0RF0RB_1RG0LE_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2847_02 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD0RA_1LE1LD_0LF0LB_1LG1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD0LA_1RE1RD_0RF0RB_1RG1RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2847_03 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD0RA_1LE1LD_0LF0LB_1LG1RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD0LA_1RE1RD_0RF0RB_1RG1LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2847_04 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD0RA_1LE1LD_0LF0LB_1LG1RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD0LA_1RE1RD_0RF0RB_1RG1LA_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2847_05 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD0RA_1LE1LD_0LF0LB_1LG1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD0LA_1RE1RD_0RF0RB_1RG1LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2847_06 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD0RA_1LE1LD_0LF0LB_1LG1RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD0LA_1RE1RD_0RF0RB_1RG1LB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2847_07 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD0RA_1LE1LD_0LF0LB_1RE0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD0LA_1RE1RD_0RF0RB_1LE0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2847_08 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD0RA_1LE1LD_0LF0LB_1RE1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD0LA_1RE1RD_0RF0RB_1LE1RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2847_09 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD1LF_1LE1LD_0LF0LB_0LG1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD1RF_1RE1RD_0RF0RB_0RG1LB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2847_10 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD1LF_1LE1LD_0LF0LB_0LG1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD1RF_1RE1RD_0RF0RB_0RG1LB_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2847_11 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD1LF_1LE1LD_0LF0LB_0LG1RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD1RF_1RE1RD_0RF0RB_0RG1LB_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2847_12 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD1LF_1LE1LD_0LF0LB_1LG1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD1RF_1RE1RD_0RF0RB_1RG1LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_2847_13 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD1RF_1LA1LE_0RB0LA_1LD1RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD1LF_1RA1RE_0LB0RA_1RD1LG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_2847_14 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD1RF_1LA1LE_1RB0LA_1LD1RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD1LF_1RA1RE_1LB0RA_1RD1LG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.
