(* SBC7_5759.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5759) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_5759_00 : ~halts (TM_from_str "1RB0RE_0LC1LB_1RD1LA_0RA0LG_0LF1RE_1RD1LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RB_1LD1RA_0LA0RG_0RF1LE_1LD1RD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5759_01 : ~halts (TM_from_str "1RB0RE_0LC1LB_1RD1LB_1RE---_1RG1RF_0RE0RA_0LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5759_02 : ~halts (TM_from_str "1RB0RE_0LC1LB_1RD1LB_1RE---_1RG1RF_0RE0RA_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5759_03 : ~halts (TM_from_str "1RB0RE_0LC1LB_1RD1RC_1RE0RF_1LD1RG_---0LG_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5759_04 : ~halts (TM_from_str "1RB0RE_0LC1LB_1RD1RC_1RE1RF_1LD1RG_---0LB_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5759_05 : ~halts (TM_from_str "1RB0RE_0LC1LB_1RD1RC_1RE1RF_1LD1RG_---0LB_0LG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5759_06 : ~halts (TM_from_str "1RB0RE_0LC1LB_1RD1RC_1RE1RF_1LD1RG_---0LB_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5759_07 : ~halts (TM_from_str "1RB0RE_0LC1LB_1RD1RC_1RE1RF_1LD1RG_---0LB_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5759_08 : ~halts (TM_from_str "1RB0RE_0LC1LB_1RD1RC_1RE1RF_1LD1RG_---0LB_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5759_09 : ~halts (TM_from_str "1RB0RE_0LC1LB_1RD1RC_1RE1RF_1LD1RG_---0LB_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5759_10 : ~halts (TM_from_str "1RB0RE_0LC1LB_1RD1RC_1RE1RF_1LD1RG_---0LB_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5759_11 : ~halts (TM_from_str "1RB0RE_0LC1LB_1RD1RC_1RE1RF_1LD1RG_---0LB_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5759_12 : ~halts (TM_from_str "1RB0RE_0LC1LB_1RD1RC_1RE1RF_1LD1RG_---0LB_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5759_13 : ~halts (TM_from_str "1RB0RE_0LC1LB_1RD1RC_1RE1RF_1LD1RG_---0LB_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5759_14 : ~halts (TM_from_str "1RB0RE_0LC1LB_1RD1RC_1RE1RF_1LD1RG_---0LE_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
