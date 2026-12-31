(* SBC7_18342.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18342) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18342_00 : ~halts (TM_from_str "1RB0LC_0LA0RD_1RD0LE_1RE1LG_0RF1LB_1LB1RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18342_01 : ~halts (TM_from_str "1RB0LC_0LA0RD_1RD0LE_1RE1RG_0RF1LB_1LB1RC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18342_02 : ~halts (TM_from_str "1RB0LC_0LA0RD_1RD1LF_0RE1LG_1LF1RC_0LC1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18342_03 : ~halts (TM_from_str "1RB0LC_0LA0RD_1RD1LF_1RE0LG_1LA0RC_0RF0LE_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18342_04 : ~halts (TM_from_str "1RB0LC_0LA0RD_1RD1LF_1RE1LG_1LA0RC_0RF0LE_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18342_05 : ~halts (TM_from_str "1RB0LC_0LA0RD_1RD1LF_1RE1RG_1LA0RC_0RF0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18342_06 : ~halts (TM_from_str "1RB0LC_0LA0RE_0LD0RB_1RE0LE_0RF0RG_1LC1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18342_07 : ~halts (TM_from_str "1RB0LC_0LA0RF_1LD1RE_0LE0RA_1RF1LD_0RC1LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18342_08 : ~halts (TM_from_str "1RB0LC_0LA0RF_1LD1RE_0LE0RB_1RF0LF_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18342_09 : ~halts (TM_from_str "1RB0LC_0LA0RG_0LD---_1LE1RF_0LF0RB_1RG0LG_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18342_10 : ~halts (TM_from_str "1RB0LC_0LA0RG_0RD1LE_1LE1RF_0LF0RB_1RC1RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18342_11 : ~halts (TM_from_str "1RB0LC_0LA0RG_0RD1LE_1LE1RF_0LF1LF_1RC1RB_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18342_12 : ~halts (TM_from_str "1RB0LC_0LA0RG_1RD0LE_1RE---_0RF1LB_1LB1RC_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18342_13 : ~halts (TM_from_str "1RB0LC_0LA0RG_1RD0LE_1RE---_0RF1LB_1LB1RC_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18342_14 : ~halts (TM_from_str "1RB0LC_0LA0RG_1RD0LE_1RE---_0RF1LB_1LB1RC_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.
