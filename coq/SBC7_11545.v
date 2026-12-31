(* SBC7_11545.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11545) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11545_00 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA0LD_0RF0LF_1RC0RD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11545_01 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA0LD_0RF1RD_1RC0RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11545_02 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA0LD_1RF---_1RG0RD_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11545_03 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA0LD_1RF---_1RG0RD_1LD1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11545_04 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA0LF_0RF0LA_1RC0RD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11545_05 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA0LF_0RF0LA_1RC0RD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11545_06 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA0LF_0RF0LB_1RC0RD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11545_07 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA0LF_0RF0LC_1RC0RD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11545_08 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA0LF_0RF0LC_1RC0RD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11545_09 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA0LF_0RF0LC_1RC0RD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11545_10 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA0LF_0RF0RF_1RC0RD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11545_11 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA0LF_0RF0RF_1RC0RD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11545_12 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA0LF_1LA0RF_1RC0RD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11545_13 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA0LF_1LA0RF_1RC0RD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11545_14 : ~halts (TM_from_str "1RB1RE_0LC1LG_1RD1LB_0RA1LF_0RF0LC_1RA0RD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
