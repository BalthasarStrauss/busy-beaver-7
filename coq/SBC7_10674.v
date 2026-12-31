(* SBC7_10674.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10674) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10674_00 : ~halts (TM_from_str "1RB1RB_1LC0LB_1RD0LB_0LA0RE_1RF0LB_1RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10674_01 : ~halts (TM_from_str "1RB1RB_1LC0LB_1RD0LB_0LA0RE_1RF0LD_1RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10674_02 : ~halts (TM_from_str "1RB1RB_1LC0LB_1RD0LB_0LA0RE_1RF1RC_0LE0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10674_03 : ~halts (TM_from_str "1RB1RB_1LC0LB_1RD0LB_1RE0RD_0LA0RF_1RG---_1RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10674_04 : ~halts (TM_from_str "1RB1RB_1LC0LB_1RD1LA_1RE0RC_0LA0RF_1RG0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10674_05 : ~halts (TM_from_str "1RB1RB_1LC0LB_1RD1LA_1RE0RC_0LA0RF_1RG0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10674_06 : ~halts (TM_from_str "1RB1RB_1LC0LB_1RD1LA_1RE0RC_0LA0RF_1RG1RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10674_07 : ~halts (TM_from_str "1RB1RB_1LC0LB_1RD1LA_1RE0RC_0LA0RF_1RG1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10674_08 : ~halts (TM_from_str "1RB1RB_1LC0LB_1RD1LA_1RE0RC_1LC0RF_1RG0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10674_09 : ~halts (TM_from_str "1RB1RB_1LC0LB_1RD1LA_1RE0RC_1LC0RF_1RG0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_10674_10 : ~halts (TM_from_str "1RB1RB_1LC0LB_1RD1LA_1RE0RD_1RF1LD_0RA0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_10674_11 : ~halts (TM_from_str "1RB1RB_1LC0LB_1RD1LA_1RE0RE_1RF---_1RG1LG_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10674_12 : ~halts (TM_from_str "1RB1RB_1LC0LB_1RD1LA_1RF0RE_0RD---_0LA0RG_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10674_13 : ~halts (TM_from_str "1RB1RB_1LC0LB_1RD1LA_1RF0RE_0RD---_0LA0RG_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10674_14 : ~halts (TM_from_str "1RB1RB_1LC0LB_1RD1LA_1RF0RE_0RD---_0LA0RG_1RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
