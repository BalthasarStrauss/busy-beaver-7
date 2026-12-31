(* SBC7_10923.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10923) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10923_00 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RD0LD_0RE0LF_1LB1RC_0RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_10923_01 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RE1LD_0LB0RG_0RF---_0RG1RA_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1RB_1LE1RD_0RB0LG_0LF---_0LG1LA_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_10923_02 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RE1LD_0LB0RG_0RF---_0RG1RA_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1RB_1LE1RD_0RB0LG_0LF---_0LG1LA_0RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10923_03 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RE1LD_0LC0RF_0RA0LD_0RG0LA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10923_04 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RE1LD_0LC0RF_0RA0LG_0RE0LA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10923_05 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RE1LD_0LC1RF_0RA1LF_---0RG_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10923_06 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RE1LD_0RB0RF_0RA0LD_0RG0LA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10923_07 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RE1LD_0RB0RF_0RA0LG_0RE0LA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10923_08 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RE1LD_0RB1RF_0RA0LG_0RE0LC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10923_09 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RE1LD_0RB1RF_0RA1LF_---0RG_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10923_10 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RF0LD_0RE0LF_1LB0RF_0RA1LG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10923_11 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RF0LD_0RE0RG_1LB---_0RA1LD_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10923_12 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RF0LD_0RE1LB_1LB0RF_0RA1LG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10923_13 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RF0LD_0RE1RB_1LB0RF_0RA1LG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10923_14 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RF1LD_0RE0RG_---1LB_0RA0LD_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
