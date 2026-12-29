(* SBC7_5506.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5506) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5506_00 : ~halts (TM_from_str "1RB0RD_0LC---_1RD0LD_0RE1LG_1LB1RF_1RD0RG_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5506_01 : ~halts (TM_from_str "1RB0RD_0LC---_1RD0LD_0RE1LG_1LB1RF_1RD1RB_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5506_02 : ~halts (TM_from_str "1RB0RD_0LC---_1RD0LD_0RE1LG_1LB1RF_1RD1RG_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5506_03 : ~halts (TM_from_str "1RB0RD_0LC---_1RD0LD_0RE1LG_1LF1RC_0LC0LG_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5506_04 : ~halts (TM_from_str "1RB0RD_0LC---_1RD0LD_0RE1LG_1LF1RC_0LC1RB_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5506_05 : ~halts (TM_from_str "1RB0RD_0LC---_1RD0LD_0RE1RB_1LB1RF_1RG0RA_1RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5506_06 : ~halts (TM_from_str "1RB0RD_0LC---_1RD0LD_1RE1LG_1RF0LA_1LC0LA_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_1LD0RD_1LE1RG_1LF0RA_1RC0RA_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5506_07 : ~halts (TM_from_str "1RB0RD_0LC---_1RD0RB_0RE1LF_1LF1RC_0LG0RA_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5506_08 : ~halts (TM_from_str "1RB0RD_0LC---_1RD0RB_0RE1LF_1LF1RC_0LG0RA_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5506_09 : ~halts (TM_from_str "1RB0RD_0LC---_1RD0RB_0RE1LF_1LF1RC_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5506_10 : ~halts (TM_from_str "1RB0RD_0LC---_1RD1LC_0RF1LE_1RE0LC_1RA1RG_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5506_11 : ~halts (TM_from_str "1RB0RD_0LC---_1RD1LC_0RF1LE_1RE0LC_1RA1RG_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5506_12 : ~halts (TM_from_str "1RB0RD_0LC---_1RD1LC_1LE1RA_1RF0LB_0LC0RG_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5506_13 : ~halts (TM_from_str "1RB0RD_0LC---_1RD1LC_1LE1RA_1RF0LB_0LC0RG_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5506_14 : ~halts (TM_from_str "1RB0RD_0LC---_1RD1LC_1LE1RA_1RF0LB_0RC0RG_0RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
