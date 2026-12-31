(* SBC7_18159.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18159) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18159_00 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_1LC1RC_0RA0RF_1RC0RG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18159_01 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RG_1LG0LE_1LA1RF_0RB---_1LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_18159_02 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RE_1LE1RD_0RB0RF_1RG0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_18159_03 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RF_0LE1RD_0RA1LA_0RB0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_18159_04 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RF_0LE1RD_0RA1LA_0RB0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_18159_05 : ~halts (TM_from_str "1RB0LD_1RC1RC_0RD0RF_1LE0RB_0LA0LG_1RG---_1LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18159_06 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RG_0LF0RE_0LC---_0RC1RB_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C F [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18159_07 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RG_0LF0RE_0LC---_1RA1RB_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C F [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_18159_08 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LB1RE_0LE1LA_1LB1RF_1RG---_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18159_09 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LB1RF_0LE1LA_1RA1RB_0RE0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18159_10 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LB1RF_0LE1LA_1RA1RB_0RE1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18159_11 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA---_1LA1RD_1LB1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18159_12 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA---_1LA1RD_1RF0LF_0RA0RG_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18159_13 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA---_1LA1RD_1RF0RG_0RB0RE_0LG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18159_14 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA---_1LA1RD_1RF1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
