(* SBC7_5765.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5765) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5765_00 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RA1RD_1LE---_0RB0LF_0RD1LG_0LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5765_01 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RE1LD_0LB0LF_1RA1RF_1LB0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_5765_02 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RE1LD_0LB0LF_1RA1RF_1LB0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5765_03 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RE1LD_0LB0LF_1RA1RF_1LD0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_5765_04 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RE1LD_0LB0LF_1RA1RG_0LE0LC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5765_05 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RE1LD_0LB0LF_1RA1RG_0LE0LC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5765_06 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RE1LD_0LB0LF_1RA1RG_0LE0RD_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5765_07 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RE1LD_0LB0LF_1RA1RG_0LE0RD_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5765_08 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RE1LD_0LB0LF_1RA1RG_1LB0LC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5765_09 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RE1LD_0LB0LF_1RA1RG_1LB0LC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5765_10 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RE1LD_0LB0LF_1RA1RG_1LB0RD_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5765_11 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RE1LD_0LB0LF_1RA1RG_1LB0RD_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5765_12 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RE1LD_0LB0LF_1RA1RG_1LD0LC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5765_13 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RE1LD_0LB0LF_1RA1RG_1LD0RD_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5765_14 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RE1LD_0LB0LF_1RA1RG_1RB0LC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.
