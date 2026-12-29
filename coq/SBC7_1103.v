(* SBC7_1103.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1103) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1103_00 : ~halts (TM_from_str "1RB0LA_0LC0RE_0RA0LD_1LA1LE_0RF---_1RG1RD_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1103_01 : ~halts (TM_from_str "1RB0LA_0LC0RE_0RA0LD_1LA1RD_0RF---_1RG1RD_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_1103_02 : ~halts (TM_from_str "1RB0LA_0LC0RE_0RF0LD_1LA0RC_1LC---_1RG0RG_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_1103_03 : ~halts (TM_from_str "1RB0LA_0LC0RE_0RG0LD_1LA0RC_0RF---_1RD1LG_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1103_04 : ~halts (TM_from_str "1RB0LA_0LC0RE_0RG0LD_1LA0RC_0RF0RB_1RD1LE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1103_05 : ~halts (TM_from_str "1RB0LA_0LC0RE_0RG0LD_1LA0RC_0RF0RE_1RD1LB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1103_06 : ~halts (TM_from_str "1RB0LA_0LC0RE_0RG0LD_1LA0RC_0RF0RE_1RD1LE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1103_07 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LA0LD_0RB0LE_0RF---_1RG1RC_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1103_08 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LA0LD_0RB0LE_0RF1RE_1RD1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1103_09 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LA0LD_0RB0LE_0RF1RG_1RD1RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1103_10 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LA0LD_0RB0LG_0RF---_1RD1RC_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1103_11 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LA0LD_0RB0LG_0RF---_1RD1RC_0RF1RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1103_12 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LA0LD_0RB1RD_0RF---_1RG1RC_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1103_13 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LA0LD_0RB1RD_0RF---_1RG1RC_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1103_14 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LA0LD_0RB1RG_0RF---_1RG1RC_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
