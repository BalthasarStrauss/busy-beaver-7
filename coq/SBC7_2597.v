(* SBC7_2597.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2597) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_2597_00 : ~halts (TM_from_str "1RB0LD_0RC0LD_1RD0RB_0LE1RF_1LA1RE_0RB1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_2597_01 : ~halts (TM_from_str "1RB0LD_0RC0LD_1RD0RB_0LE1RF_1LA1RE_0RB1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_2597_02 : ~halts (TM_from_str "1RB0LD_0RC0LD_1RD0RB_0LE1RF_1LA1RE_0RB1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_2597_03 : ~halts (TM_from_str "1RB0LD_0RC0LD_1RD0RB_0LE1RF_1LA1RE_0RB1RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_2597_04 : ~halts (TM_from_str "1RB0LD_0RC0LD_1RD0RB_0LE1RG_1LA1RF_0LG---_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_2597_05 : ~halts (TM_from_str "1RB0LD_0RC0LD_1RD0RG_0LE1RF_1LA1RE_0RB0LD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_2597_06 : ~halts (TM_from_str "1RB0LD_0RC0LD_1RD0RG_0LE1RF_1LA1RE_0RB0LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_2597_07 : ~halts (TM_from_str "1RB0LD_0RC0LD_1RD0RG_0LE1RF_1LA1RE_0RB0LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_2597_08 : ~halts (TM_from_str "1RB0LD_0RC0LD_1RD0RG_0LE1RF_1LA1RE_0RB0RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_2597_09 : ~halts (TM_from_str "1RB0LD_0RC0LD_1RD0RG_0LE1RF_1LA1RE_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_2597_10 : ~halts (TM_from_str "1RB0LD_0RC0LD_1RD0RG_0LE1RF_1LA1RE_0RB0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_2597_11 : ~halts (TM_from_str "1RB0LD_0RC0LD_1RD0RG_0LE1RF_1LA1RE_0RB1LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_2597_12 : ~halts (TM_from_str "1RB0LD_0RC0LD_1RD0RG_0LE1RF_1LA1RE_0RB1RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_2597_13 : ~halts (TM_from_str "1RB0LD_0RC0LD_1RD0RG_0LE1RF_1LA1RE_0RB1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_2597_14 : ~halts (TM_from_str "1RB0LD_0RC0LD_1RD1RG_0LE1RF_1LA1RE_0RB0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.
