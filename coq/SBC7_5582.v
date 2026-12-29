(* SBC7_5582.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5582) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5582_00 : ~halts (TM_from_str "1RB0RD_0RC1LG_1LD1RB_0LE1LE_0RA1LF_0LA---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1RG_1RD1LB_0RE1RE_0LA1RF_0RA---_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5582_01 : ~halts (TM_from_str "1RB0RD_0RC1LG_1LD1RE_0LE0RB_1RF0LF_0RC1LA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5582_02 : ~halts (TM_from_str "1RB0RD_0RC1LG_1LD1RE_0LE0RF_1RF0LB_0RC1LA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5582_03 : ~halts (TM_from_str "1RB0RD_0RC1LG_1LD1RE_0LE0RF_1RF0LB_0RC1LA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=101 *)
Lemma sbc7_5582_04 : ~halts (TM_from_str "1RB0RD_0RC1LG_1RD1LF_1RE1RA_0LF0LE_0LG1LC_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1;0;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5582_05 : ~halts (TM_from_str "1RB0RD_0RC1LG_1RD1RA_1LC0LE_---1LF_0LA0RB_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5582_06 : ~halts (TM_from_str "1RB0RD_0RC1LG_1RD1RA_1LC0LE_---1LF_0LA1RD_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5582_07 : ~halts (TM_from_str "1RB0RD_0RC1LG_1RD1RA_1LC0LE_---1LF_0LA1RD_0RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5582_08 : ~halts (TM_from_str "1RB0RD_0RC1RA_1RD0LB_0RE0RB_0LF---_1LG1LF_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5582_09 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LC1LD_0LE0LG_0LF0RA_0RA---_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RC1RD_0RE0RG_0RF0LA_0LA---_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5582_10 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LC1LD_0LE0LG_0LF0RA_1RA---_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RC1RD_0RE0RG_0RF0LA_1LA---_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5582_11 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LC1LD_0LE0LG_0LF0RA_1RD---_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RC1RD_0RE0RG_0RF0LA_1LD---_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5582_12 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LC1LD_0LE0LG_0LF0RE_0RA---_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RC1RD_0RE0RG_0RF0LE_0LA---_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5582_13 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LC1LD_0LE0LG_1LF0RA_0LA---_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RC1RD_0RE0RG_1RF0LA_0RA---_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5582_14 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LC1LD_0LE0LG_1LF0RA_0RB---_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RC1RD_0RE0RG_1RF0LA_0LB---_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.
