(* SBC7_3567.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3567) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3567_00 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_1RB1RA_1LG1RF_0LB0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_1LB1LA_1RG1LF_0RB0RB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3567_01 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_1RB1RA_1LG1RF_0LB0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_1LB1LA_1RG1LF_0RB0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3567_02 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_1RB1RA_1LG1RF_1LE0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_1LB1LA_1RG1LF_1RE0RB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3567_03 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_1RB1RA_1RF0RA_0LF0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_1LB1LA_1LF0LA_0RF0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3567_04 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_1RB1RA_1RF0RD_0LF0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_1LB1LA_1LF0LD_0RF0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3567_05 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_1RF1RA_0LB0RF_0LG---_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_1LF1LA_0RB0LF_0RG---_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3567_06 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_1RF1RA_0LB0RF_0LG---_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_1LF1LA_0RB0LF_0RG---_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3567_07 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_1RF1RA_0LF1RE_1LC0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_1LF1LA_0RF1LE_1RC0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3567_08 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_1RF1RA_0LG0RA_1LC---_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_1LF1LA_0RG0LA_1RC---_1LE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3567_09 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_1RF1RA_0RF0RA_0LG---_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_1LF1LA_0LF0LA_0RG---_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3567_10 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_1RF1RA_1LG0RA_1LC---_0RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_1LF1LA_1RG0LA_1RC---_0LG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3567_11 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_1RF1RA_1LG0RA_1LC---_0RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_1LF1LA_1RG0LA_1RC---_0LG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3567_12 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_1RF1RA_1LG0RA_1LC0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_1LF1LA_1RG0LA_1RC0RB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3567_13 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_1RF1RA_1LG0RA_1LC0LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_1LF1LA_1RG0LA_1RC0RF_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3567_14 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_1RF1RA_1RG0RA_1LC---_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_1LF1LA_1LG0LA_1RC---_0RG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
