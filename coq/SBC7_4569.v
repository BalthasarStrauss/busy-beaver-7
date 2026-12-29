(* SBC7_4569.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4569) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_4569_00 : ~halts (TM_from_str "1RB0LG_1RC1RC_1RD1RE_1LC1LB_0RB1RF_1LA---_1LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_4569_01 : ~halts (TM_from_str "1RB0LG_1RC1RC_1RD1RE_1LC1RE_0RB1RF_1LA---_1LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_4569_02 : ~halts (TM_from_str "1RB0LG_1RC1RC_1RD1RE_1LD1LB_0RB1RF_1LA---_1LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_4569_03 : ~halts (TM_from_str "1RB0LG_1RC1RC_1RD1RE_1LD1RE_0RB1RF_1LA---_1LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_4569_04 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LB0LD_0LE1LA_1RG0RF_0RE---_1LB1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=111 *)
Lemma sbc7_4569_05 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LB0LE_1RE---_1LF0RB_0RA0LC_1RG1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4569_06 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LB0RD_0RE---_1LF1RG_0LG1RA_0RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_4569_07 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LB1RC_1RE---_1LF0RB_0RG0LA_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_4569_08 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LB1RC_1RE---_1LF0RB_0RG0LA_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_4569_09 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LB1RD_1RE---_1LF0RB_0RG0LA_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_4569_10 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LB1RD_1RE---_1LF0RB_0RG0LA_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_4569_11 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LC1RD_1RE---_1LF0RB_0RG0LA_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_4569_12 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LC1RD_1RE---_1LF0RB_0RG0LA_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_4569_13 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LC1RD_1RE0RC_0LF0RB_1LA1RF_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4569_14 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LB0LC_0RA0RE_0LF0RB_1LA---_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
