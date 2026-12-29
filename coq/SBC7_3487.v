(* SBC7_3487.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3487) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3487_00 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RF_1RC1RG_0LB1LA_0RB0LB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3487_01 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RF_1RC1RG_0LB1LA_0RB0LD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3487_02 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RF_1RC1RG_0LB1LA_0RB0LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3487_03 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RF_1RC1RG_0LB1LA_0RB1RC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_3487_04 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RF_1RC1RG_0LB1LA_0RB1RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3487_05 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RF_1RC1RG_0LB1LA_0RB1RC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3487_06 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RF_1RC1RG_0LB1LA_0RB1RC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3487_07 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RG_1RC1RE_0LB0RF_0LC---_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3487_08 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RG_1RC1RE_0LB0RF_0LC---_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3487_09 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RG_1RC1RE_0LB0RF_0LC---_0RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111 d1=110 d1a=11 *)
Lemma sbc7_3487_10 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD---_0RA1RF_1LA0RF_1LG1RB_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [1;1;0] [1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3487_11 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD---_1RA0RF_1RF1LA_1LG1RD_0RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3487_12 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD---_1RA0RF_1RF1LA_1LG1RD_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3487_13 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD0LA_1RE---_0LG1RF_1LC0RB_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3487_14 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD0LA_1RE---_0LG1RF_1LC0RB_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.
