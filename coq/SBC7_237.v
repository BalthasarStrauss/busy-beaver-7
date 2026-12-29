(* SBC7_237.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 237) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=101011 d1=001011 d1a=- *)
Lemma sbc7_237_00 : ~halts (TM_from_str "1RB---_0LC0RD_1LF1LA_0RE0LF_1RF1RB_1LG0RG_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RF1RA_0LE0RF_1LF1LB_1RG0LG_0LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_237_01 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE0LD_1LB1LF_0RF1RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_237_02 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE0LD_1LF1RG_0RF1LB_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_237_03 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE0LG_1LB1RF_0RB1RA_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_237_04 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE0LG_1LB1RF_0RB1RA_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_237_05 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE0LG_1LB1RF_0RB1RA_0RE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_237_06 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE0LG_1LB1RF_0RB1RA_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_237_07 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE0RG_1LB1RF_0RB0LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_237_08 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE1LG_1LB1RF_0RB1RA_0RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_237_09 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE1RB_1LB1RF_0RB0RG_0LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_237_10 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE1RB_1LF1RG_0LC---_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_237_11 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE1RF_1LF1RG_0LC---_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_237_12 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE1RF_1LF1RG_0LC0RB_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_237_13 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB0LG_0LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_237_14 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE1RG_1LB1RF_1LD1RA_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
