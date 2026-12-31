(* SBC7_10525.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10525) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10525_00 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RD1RB_1LD1LE_0LF0LG_0LA0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LC_0LD1LB_1RD1RE_0RF0RG_0RA0RD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10525_01 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RD1RB_1LD1LE_0LF0LG_0LA0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LC_0LD1LB_1RD1RE_0RF0RG_0RA0RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10525_02 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RD1RB_1LD1LE_0LF0LG_0LA0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LC_0LD1LB_1RD1RE_0RF0RG_0RA0RD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10525_03 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RD1RB_1LD1LE_0LF1LG_0LA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LC_0LD1LB_1RD1RE_0RF1RG_0RA0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10525_04 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RD1RC_1LE0RA_0LF---_1RD0LG_1LF1LG") c0.
Proof. solve_sbc7_vm 5000%N 1%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1100 d1a=- *)
Lemma sbc7_10525_05 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RE0LD_1LB1LG_1RF0RA_0RA0RC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1100 d1a=- *)
Lemma sbc7_10525_06 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RE0LD_1LB1LG_1RF0RA_0RA1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10525_07 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RG1RD_0LE1RD_1RG0LF_1LE1LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_10525_08 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LD1RD_1RA0RE_1LF0RG_1LG---_1LC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_10525_09 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LE0LD_1LC0LF_0RA---_1LC1LG_0RG1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_10525_10 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LE0LD_1LC0LF_0RA0LG_0LE0RC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_10525_11 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LE0LD_1LC0LF_0RA0LG_0LE0RC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_10525_12 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LE0LD_1LC0LF_0RA0LG_0LE1RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_10525_13 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LE0LD_1LC0LF_0RA1RE_1LC1LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_10525_14 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LE0LD_1LC1LF_0RA---_0RC1LG_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
