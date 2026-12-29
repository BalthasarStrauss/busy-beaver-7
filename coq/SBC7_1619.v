(* SBC7_1619.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1619) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1619_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LG1LD_1LA---_1RB0RF_1RB1LG_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RG1RD_1RA---_1LB0LF_1LB1RG_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1619_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LG1LD_1LA---_1RB1RF_0LB1LG_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RG1RD_1RA---_1LB1LF_0RB1RG_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1619_02 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LG1LD_1LA---_1RB1RF_0LB1LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RG1RD_1RA---_1LB1LF_0RB1RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1619_03 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LG1LD_1LA---_1RB1RF_0LB1LG_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RG1RD_1RA---_1LB1LF_0RB1RG_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1619_04 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1LA0LB_1RF0LB_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1619_05 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1LA0LB_1RF1RA_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1619_06 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1LA0LB_1RF1RC_0LE0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1619_07 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1LA0LB_1RF1RC_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1619_08 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1LB0LA_0RF1RA_0RG0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LB0RD_1RB0RA_0LF1LA_0LG0RF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1619_09 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1LB0LA_0RF1RA_0RG0LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LB0RD_1RB0RA_0LF1LA_0LG0RF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1619_10 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1LB0LA_0RF1RA_1RG0LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LB0RD_1RB0RA_0LF1LA_1LG0RA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1619_11 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1LB0LA_0RF1RA_1RG0LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LB0RD_1RB0RA_0LF1LA_1LG0RC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1619_12 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1LB0LA_0RF1RA_1RG0LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LB0RD_1RB0RA_0LF1LA_1LG0RF_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1619_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1LB0LA_0RF1RC_0RG0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LB0RD_1RB0RA_0LF1LC_0LG0RF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1619_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1LB0LA_0RF1RC_0RG0LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LB0RD_1RB0RA_0LF1LC_0LG0RF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.
