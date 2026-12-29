(* SBC7_3570.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3570) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3570_00 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LE1RB_1RC1LF_1LD0LE_0LB0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RE1LB_1LC1RF_1RD0RE_0RB0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3570_01 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LF1LD_0RA---_0LB0RG_1RG1LF_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3570_02 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LF1LD_0RA---_0LB0RG_1RG1LF_0RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3570_03 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LF1LD_0RA---_0LB0RG_1RG1LF_1LC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3570_04 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LF1LD_0RA---_0LB0RG_1RG1LF_1LG1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3570_05 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LF1LD_0RA---_0LB0RG_1RG1LF_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3570_06 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LF1LD_0RA---_0LB0RG_1RG1LF_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3570_07 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LF1LD_0RA0RG_0LB1RC_1RG1LF_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3570_08 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LF1RB_1LE0RC_0LF1RG_1RB1LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RF1LB_1RE0LC_0RF1LG_1LB1RD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_3570_09 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LF1RD_0LG0RE_1LC1RD_1LA0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RF1LD_0RG0LE_1RC1LD_1RA0RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3570_10 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LF1RD_1RG1LA_1LF---_1RG0LB_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RF1LD_1LG1RA_1RF---_1LG0RB_1RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=101011 d1a=1 *)
Lemma sbc7_3570_11 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RB1LA_1LB0RE_1LF0RC_0LG---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1LB1RA_1RB0LE_1RF0LC_0RG---_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3570_12 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RD1LA_---1RE_0RF0RG_0LA1LC_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3570_13 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RD1LA_---1RE_0RF0RG_0LA1RE_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3570_14 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RD1LB_1LE1RC_0LB0LF_---1LG_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1LD1RB_1RE1LC_0RB0RF_---1RG_1RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D G E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.
