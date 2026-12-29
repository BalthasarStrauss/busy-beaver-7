(* SBC7_7819.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7819) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7819_00 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LB0RE_1LF0RB_1RC0RB_0RA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RD_1RB0LE_1RF0LB_1LC0LB_0LA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7819_01 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LB0RE_1LF0RB_1RC0RE_0RA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RD_1RB0LE_1RF0LB_1LC0LE_0LA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7819_02 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LB0RE_1LF0RE_1RC0RB_0RA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RD_1RB0LE_1RF0LE_1LC0LB_0LA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7819_03 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LB0RE_1LF0RE_1RC0RE_0RA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RD_1RB0LE_1RF0LE_1LC0LE_0LA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7819_04 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LB0RE_1LF1LC_1RC0RB_0RA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RD_1RB0LE_1RF1RC_1LC0LB_0LA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7819_05 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LB0RE_1LF1LC_1RC0RE_0RA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RD_1RB0LE_1RF1RC_1LC0LE_0LA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7819_06 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LB0RF_---1LE_1LF0LG_0LA0RG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RD_1RB0LF_---1RE_1RF0RG_0RA0LG_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7819_07 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LB0RF_---1LE_1LF0LG_0LA0RG_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RD_1RB0LF_---1RE_1RF0RG_0RA0LG_0LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7819_08 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LB0RF_1LE1RE_1LA0LG_1RC0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RD_1RB0LF_1RE1LE_1RA0RG_1LC0LF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=011111 d1a=- *)
Lemma sbc7_7819_09 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LB1RE_---0LE_1RF1LG_0RG0LC_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G G C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7819_10 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LB1RF_0LE1LD_1RE1RA_---0RG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_7819_11 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LD1LF_1LF0RE_0LA0RD_0LG0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RD_1RD1RF_1RF0LE_0RA0LD_0RG0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7819_12 : ~halts (TM_from_str "1RB1LC_1RC0LD_1RD0RE_1LB0LD_1RF0RE_0RA0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7819_13 : ~halts (TM_from_str "1RB1LC_1RC0LD_1RD0RG_1LE0RB_0RA0LF_1LE0LD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7819_14 : ~halts (TM_from_str "1RB1LC_1RC0LD_1RD0RG_1LE0RB_0RA0LF_1LE0LF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
