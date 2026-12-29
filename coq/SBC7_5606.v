(* SBC7_5606.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5606) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5606_00 : ~halts (TM_from_str "1RB0RD_1LC0LF_1LF1RD_0RC1LE_0LB0RA_0LG---_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RF_1RF1LD_0LC1RE_0RB0LA_0RG---_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5606_01 : ~halts (TM_from_str "1RB0RD_1LC0LF_1LF1RD_0RC1LE_0LB0RA_0LG---_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RF_1RF1LD_0LC1RE_0RB0LA_0RG---_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5606_02 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE---_0RF0RE_0LA0RG_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5606_03 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE---_0RF0RE_0LA1RG_0LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5606_04 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE---_1RC1RF_0RG1RB_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5606_05 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE0RD_1RC1RF_0RD1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5606_06 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE0RG_0RF0RE_0LA0RD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5606_07 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE0RG_0RF0RE_0LA0RD_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5606_08 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE1RA_0RF0RE_0LA1LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5606_09 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE1RA_0RF0RE_0LG0RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5606_10 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE1RC_---0RF_0RG1RA_1LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5606_11 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE1RG_0RF0RE_0LA0RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5606_12 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE1RG_0RF0RE_0LA0RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5606_13 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE1RG_0RF0RE_0LG0RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5606_14 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE1RG_0RF0RE_1LG0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
