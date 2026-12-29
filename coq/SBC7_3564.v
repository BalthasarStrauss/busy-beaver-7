(* SBC7_3564.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3564) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_3564_00 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_0RA1RE_0LB0LF_1LG0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_0LA1LE_0RB0RF_1RG0RC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_3564_01 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_0RA1RE_0LB0LF_1LG0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_0LA1LE_0RB0RF_1RG0RC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_3564_02 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_0RA1RE_0LB0LF_1LG0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_0LA1LE_0RB0RF_1RG0RC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_3564_03 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_0RA1RE_0LB0LF_1RE0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_0LA1LE_0RB0RF_1LE0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=111111 d1a=111 *)
Lemma sbc7_3564_04 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_0RF1RA_0LB0RA_0RG---_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_0LF1LA_0RB0LA_0LG---_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3564_05 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_0RF1RA_0LB1RF_0LG---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_0LF1LA_0RB1LF_0RG---_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3564_06 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_0RF1RA_0LB1RF_0LG---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_0LF1LA_0RB1LF_0RG---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3564_07 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_0RF1RA_0LG0RA_0LA---_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_0LF1LA_0RG0LA_0RA---_1LE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3564_08 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_0RF1RA_1LG0RA_0LA---_0RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_0LF1LA_1RG0LA_0RA---_0LG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3564_09 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_0RF1RA_1LG0RA_0LA0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_0LF1LA_1RG0LA_0RA0RB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3564_10 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_0RF1RA_1RF0RA_0LG---_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_0LF1LA_1LF0LA_0RG---_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3564_11 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_0RF1RA_1RG0RA_0LA---_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_0LF1LA_1LG0LA_0RA---_0RG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3564_12 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_0RG1RA_0LB1RF_0LF0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_0LG1LA_0RB1LF_0RF0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3564_13 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_0RG1RA_0LF1RE_1LC0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_0LG1LA_0RF1LE_1RC0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3564_14 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_0RG1RA_1RG0RF_1RB0LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_0LG1LA_1LG0LF_1LB0RB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
