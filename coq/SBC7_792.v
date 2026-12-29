(* SBC7_792.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 792) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_792_00 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0LE1LA_0RC0LF_0RG1LD_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LF1RD_0RE1RA_0LC0RF_0LG1RD_0RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_792_01 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE0LD_1RD0LB_0LB0RA_0RF1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_792_02 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE0LD_1RD0LB_1LD0RA_0RF1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_792_03 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1LD_0RC0LB_0LC1RA_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_792_04 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1LD_0RC0LB_0LE1RA_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_792_05 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1LD_0RC0LB_0RA1RA_0LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_792_06 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1LD_0RC0LB_0RA1RA_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_792_07 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1LD_0RC0LB_0RA1RG_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_792_08 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1LD_0RC0LB_1LD1RA_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_792_09 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1LD_0RC0LB_1LE1RA_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_792_10 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RB_0LB0LD_0LD0RA_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_792_11 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RB_0LB0LD_1LD0RA_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_792_12 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RB_0LC0LB_0LB0RA_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_792_13 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RB_0LE0LB_0LB0RA_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_792_14 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RB_0LF0LB_0LB0RA_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
