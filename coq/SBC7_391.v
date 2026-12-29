(* SBC7_391.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 391) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_391_00 : ~halts (TM_from_str "1RB---_0LC0LG_1LE0RD_1RC1RD_0LA1LF_1LG1LB_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1RE0LD_1LC1LD_0RA1RF_1RG1RB_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_391_01 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1LB1RF_1RD0RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_391_02 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1LB1RF_1RD0RG_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_391_03 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1LB1RF_1RD0RG_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_391_04 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1RF1RC_0LB1RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_391_05 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1RF1RC_0LB1RG_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_391_06 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1RF1RC_0LC1RG_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_391_07 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1RF1RC_0LG1RG_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_391_08 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1RF1RC_1LB1RG_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_391_09 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1RF1RC_1LB1RG_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_391_10 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1RF1RC_1LE1RG_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_391_11 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1RF1RC_1LE1RG_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_391_12 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1RF1RC_1LF1RG_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_391_13 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1RF1RC_1LG1RG_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_391_14 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1RF1RC_1LG1RG_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
