(* SBC7_12035.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12035) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12035_00 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RD1LD_0LB0RE_0RA0LB_1RE1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12035_01 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RD1LD_0LB0RE_0RA0LC_0RE1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12035_02 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RD1LD_0LB0RE_0RA0LC_1RC1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_12035_03 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RD1LD_0LB1RE_0RA0LB_0RE1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_12035_04 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RD1LD_0LB1RE_0RA0LB_1RC1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_12035_05 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RD1LD_0LB1RE_0RA0LB_1RE1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_12035_06 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RD1LD_0LB1RE_0RA0LE_1RC1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_12035_07 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RD1LD_0LB1RE_0RA0LE_1RD1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_12035_08 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RE0LD_1RE1LG_0LA0RA_1RB---_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_12035_09 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RE0LD_1RE1LG_0LA0RF_1RB---_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_12035_10 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RE0LD_1RE1LG_1LA0RA_---1RB_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12035_11 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RE1LD_0LB0LG_1RA0RE_---0RC_0RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_12035_12 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RE1LD_0LB0LG_1RA0RE_---0RG_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_12035_13 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RE1LD_0LB0LG_1RA0RE_---0RG_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111 d1=100 d1a=- *)
Lemma sbc7_12035_14 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RE1LD_1LB0LG_0RA1RA_---1RE_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;1] [1;0;0] [1;1;1] (@nil Sym) [1] 15000%N. Qed.
