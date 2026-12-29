(* SBC7_4937.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4937) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4937_00 : ~halts (TM_from_str "1RB0RB_0LC0RD_1RD0LD_0RE1RB_1LB1RF_1RG---_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4937_01 : ~halts (TM_from_str "1RB0RB_0LC0RD_1RD0LD_0RE1RF_1LF1RG_0LC---_1LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4937_02 : ~halts (TM_from_str "1RB0RB_0LC0RD_1RD1LB_0RE0LA_1LB1RF_0RB0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4937_03 : ~halts (TM_from_str "1RB0RB_0LC0RD_1RD1LB_0RE0LA_1LB1RF_0RB1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4937_04 : ~halts (TM_from_str "1RB0RB_0LC0RD_1RD1LB_0RE0LA_1LB1RF_1LG1LF_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4937_05 : ~halts (TM_from_str "1RB0RB_0LC0RD_1RD1LB_0RE0LE_1LB1RF_1LG1LF_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4937_06 : ~halts (TM_from_str "1RB0RB_0LC0RD_1RD1LB_0RE0LE_1LB1RF_1RG---_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4937_07 : ~halts (TM_from_str "1RB0RB_0LC0RD_1RD1LC_0LG1RE_1RF0LB_1RA---_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4937_08 : ~halts (TM_from_str "1RB0RB_0LC0RE_0RE1LD_1LE0LG_1RF0LA_1LE0RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0LE_0LE1RD_1RE0RG_1LF0RA_1RE0LB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4937_09 : ~halts (TM_from_str "1RB0RB_0LC0RE_0RF1LD_1RE1LD_0LB1RF_1RG0LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4937_10 : ~halts (TM_from_str "1RB0RB_0LC0RE_0RF1LD_1RE1LD_1LC1RF_1RG0LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4937_11 : ~halts (TM_from_str "1RB0RB_0LC0RE_1LF1RD_1RE0LG_0RC1LA_0LD---_0RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_4937_12 : ~halts (TM_from_str "1RB0RB_0LC0RE_1LG1LD_1RB0LE_1LF0RA_1LD0LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0LE_1RG1RD_1LB0RE_1RF0LA_1RD0RA_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4937_13 : ~halts (TM_from_str "1RB0RB_0LC0RE_1RE1RD_1LB1RF_0RD0LD_0RB1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4937_14 : ~halts (TM_from_str "1RB0RB_0LC0RE_1RE1RD_1LB1RG_0RF0LD_1LB1RC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
