(* SBC7_11037.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11037) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11037_00 : ~halts (TM_from_str "1RB1RC_1LA0LC_1RF1LD_0LE1RB_0LC1RB_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11037_01 : ~halts (TM_from_str "1RB1RC_1LA0LC_1RF1LD_0LE1RB_0LC1RE_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11037_02 : ~halts (TM_from_str "1RB1RC_1LA0LC_1RF1LD_0LE1RB_1RD0LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11037_03 : ~halts (TM_from_str "1RB1RC_1LA0LC_1RF1LD_0LE1RE_0LC0LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11037_04 : ~halts (TM_from_str "1RB1RC_1LA0LC_1RF1LD_0LE1RE_1RD0LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11037_05 : ~halts (TM_from_str "1RB1RC_1LA0LC_1RG1LD_0LC0RE_0RG0RF_0LB---_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_11037_06 : ~halts (TM_from_str "1RB1RC_1LA0LC_1RG1LD_0LF0LE_0RA0RF_0LC0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11037_07 : ~halts (TM_from_str "1RB1RC_1LA0LC_1RG1LD_0LF0LE_0RA0RG_0LC0LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11037_08 : ~halts (TM_from_str "1RB1RC_1LA0LC_1RG1LD_0LF0LE_0RA0RG_0LC0LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11037_09 : ~halts (TM_from_str "1RB1RC_1LA0LC_1RG1LD_0LF0LE_0RA0RG_0LC0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11037_10 : ~halts (TM_from_str "1RB1RC_1LA0LC_1RG1LD_0LF0LE_0RA0RG_0LC1LA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11037_11 : ~halts (TM_from_str "1RB1RC_1LA0LC_1RG1LD_0LF0LE_0RA0RG_0LC1LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11037_12 : ~halts (TM_from_str "1RB1RC_1LA0LC_1RG1LD_0LF0LE_0RA0RG_0LC1RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11037_13 : ~halts (TM_from_str "1RB1RC_1LA0LC_1RG1LD_0LF0LE_0RA0RG_1RD0LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_11037_14 : ~halts (TM_from_str "1RB1RC_1LA0LC_1RG1LD_0LF0LE_0RA1RG_0LC0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.
