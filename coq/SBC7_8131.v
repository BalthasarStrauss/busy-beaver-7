(* SBC7_8131.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8131) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8131_00 : ~halts (TM_from_str "1RB1LD_0RC1LA_0LD1RE_0LA0RB_0RF0RG_1RG1RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8131_01 : ~halts (TM_from_str "1RB1LD_0RC1LA_0LD1RE_0LA0RB_0RF0RG_1RG1RC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8131_02 : ~halts (TM_from_str "1RB1LD_0RC1LA_0LD1RE_0LA0RB_0RF0RG_1RG1RC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8131_03 : ~halts (TM_from_str "1RB1LD_0RC1LA_0LD1RE_0LA1RE_1RF0RF_0RB0LG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8131_04 : ~halts (TM_from_str "1RB1LD_0RC1LA_0LD1RE_0LA1RE_1RF0RF_0RB0LG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8131_05 : ~halts (TM_from_str "1RB1LD_0RC1LA_0LD1RE_0LA1RE_1RF0RG_0RA0RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8131_06 : ~halts (TM_from_str "1RB1LD_0RC1LA_0LD1RE_0LA1RE_1RF0RG_0RB0RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8131_07 : ~halts (TM_from_str "1RB1LD_0RC1LA_0LD1RE_0LA1RE_1RF0RG_0RD0RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8131_08 : ~halts (TM_from_str "1RB1LD_0RC1LA_0LD1RE_0LA1RE_1RF0RG_0RG0RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8131_09 : ~halts (TM_from_str "1RB1LD_0RC1LA_0LD1RE_0LA1RE_1RF0RG_1LC0RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8131_10 : ~halts (TM_from_str "1RB1LD_0RC1LA_0LD1RE_0LA1RE_1RF0RG_1LD0RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8131_11 : ~halts (TM_from_str "1RB1LD_0RC1LA_0LD1RE_0LA1RE_1RF0RG_1RB0RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_8131_12 : ~halts (TM_from_str "1RB1LD_0RC1LA_0LD1RE_0LA1RF_0RD0RC_1RE0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8131_13 : ~halts (TM_from_str "1RB1LD_0RC1LA_0LD1RE_0LA1RG_1RF1RD_0RB0RC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8131_14 : ~halts (TM_from_str "1RB1LD_0RC1LA_1LD0RD_0LE0RB_1RB1LF_0LG---_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RA_1RD0LD_0RE0LB_1LB1RF_0RG---_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
