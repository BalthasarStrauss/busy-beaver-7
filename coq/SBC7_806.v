(* SBC7_806.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 806) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_806_00 : ~halts (TM_from_str "1RB---_1LC1LD_1LF1RD_1LF0RE_0RF0LA_1RG0LG_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_806_01 : ~halts (TM_from_str "1RB---_1LC1LD_1RA1LD_0LE0RF_1LF0RA_0LC1RG_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_806_02 : ~halts (TM_from_str "1RB---_1LC1LD_1RB0LB_0RG1RE_1LB0RF_1RD1RF_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_806_03 : ~halts (TM_from_str "1RB---_1LC1LD_1RB1LA_0LG0RE_1LF1RE_0LB1RD_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_1LB1RA_0RG0LE_1RF1LE_0RB1LD_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_806_04 : ~halts (TM_from_str "1RB---_1LC1LD_1RD0LB_0LA0RE_1RF1RG_0LE0RG_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_806_05 : ~halts (TM_from_str "1RB---_1LC1LD_1RD0LB_0LA0RE_1RF1RG_0RD0RG_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_806_06 : ~halts (TM_from_str "1RB---_1LC1LD_1RD0LB_0LA0RE_1RF1RG_1LE0RG_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_806_07 : ~halts (TM_from_str "1RB---_1LC1LD_1RD0LB_0LA0RE_1RF1RG_1RB0RG_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_806_08 : ~halts (TM_from_str "1RB---_1LC1LD_1RD0LB_0RG0RE_1RF0LB_0RD0RF_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_806_09 : ~halts (TM_from_str "1RB---_1LC1LD_1RD0LB_0RG1RE_1LB0RF_1RD1RF_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_806_10 : ~halts (TM_from_str "1RB---_1LC1LD_1RD0LB_0RG1RE_1LE0RF_1RD1RF_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_806_11 : ~halts (TM_from_str "1RB---_1LC1LD_1RD0LB_1LC0RE_1RF1RC_0LB0RG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_806_12 : ~halts (TM_from_str "1RB---_1LC1LD_1RD0LB_1LC0RE_1RF1RC_0LE0RG_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_806_13 : ~halts (TM_from_str "1RB---_1LC1LD_1RD0LB_1LC0RE_1RF1RC_0LG0RG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_806_14 : ~halts (TM_from_str "1RB---_1LC1LD_1RD0LB_1LC0RE_1RF1RC_1RD0RG_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
