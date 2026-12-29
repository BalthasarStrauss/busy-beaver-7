(* SBC7_5906.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5906) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_5906_00 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RF0LD_0LE1RB_1RC0LA_1RG---_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_0LF0RD_0RE1LB_1LC0RA_1LG---_0RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_5906_01 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RF0LD_0LE1RB_1RC0LA_1RG---_0LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_0LF0RD_0RE1LB_1LC0RA_1LG---_0RG1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_5906_02 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RF0LD_0LE1RB_1RC0LA_1RG---_1LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_0LF0RD_0RE1LB_1LC0RA_1LG---_1RD1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5906_03 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RG0LD_1RA0LA_1LF0RF_1RC---_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5906_04 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD1LC_1RA0LB_0RG0RF_0LG0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD1RC_1LA0RB_0LG0LF_0RG0RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_5906_05 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD1LC_1RA0LB_0RG0RF_0LG0LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD1RC_1LA0RB_0LG0LF_0RG0RF_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5906_06 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD1LC_1RA0LB_0RG0RF_1RA0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD1RC_1LA0RB_0LG0LF_1LA0RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5906_07 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD1LC_1RA0LB_0RG0RF_1RA0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD1RC_1LA0RB_0LG0LF_1LA0RD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5906_08 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD1LC_1RA0LB_0RG0RF_1RA0LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD1RC_1LA0RB_0LG0LF_1LA0RF_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5906_09 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD1LC_1RA0LB_0RG0RF_1RA0LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD1RC_1LA0RB_0LG0LF_1LA0RF_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5906_10 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD1LC_1RA0LB_1RG0RF_1RA0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD1RC_1LA0RB_1LG0LF_1LA0RD_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5906_11 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD1LC_1RA0LB_1RG0RF_1RA0LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD1RC_1LA0RB_1LG0LF_1LA0RF_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_5906_12 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD1LC_1RA0LB_1RG0RF_1RA0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD1RC_1LA0RB_1LG0LF_1LA0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5906_13 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD1LC_1RA0LE_0RG0RF_1RA0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD1RC_1LA0RE_0LG0LF_1LA0RD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5906_14 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD1LC_1RA0LE_0RG0RF_1RA0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD1RC_1LA0RE_0LG0LF_1LA0RF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
