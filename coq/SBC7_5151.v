(* SBC7_5151.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5151) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5151_00 : ~halts (TM_from_str "1RB0RC_0LC0LF_1LD1RC_1RE0LB_1RA0RF_0RE0LG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5151_01 : ~halts (TM_from_str "1RB0RC_0LC0LF_1LD1RC_1RE0LB_1RA0RF_0RE0LG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5151_02 : ~halts (TM_from_str "1RB0RC_0LC0LF_1LD1RC_1RE0LB_1RA0RF_0RE1LG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_5151_03 : ~halts (TM_from_str "1RB0RC_0LC0LF_1LE1LD_0LB1RF_1RD---_0RG1LA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5151_04 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RA0RD_0RE---_1LB1RA_0LG1LF_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5151_05 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RA0RD_0RE---_1LB1RA_0LG1LF_0LC0RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5151_06 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RA0RD_0RE---_1LB1RA_0LG1LF_0LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5151_07 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RA0RD_0RE1RA_1LB---_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5151_08 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RA0RD_1RE1RA_1LF---_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_5151_09 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RA0RD_1RE1RC_1LF0LA_1LG0LE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5151_10 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RA1RD_0RE0LA_1LA---_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5151_11 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RA1RD_0RE0LA_1LF---_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_5151_12 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RB1LD_1RE0LB_1RA0RF_0RE0LG_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5151_13 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RB1LD_1RE0LB_1RA0RF_0RE0LG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5151_14 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RB1LD_1RE0LB_1RA0RF_0RE0LG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
