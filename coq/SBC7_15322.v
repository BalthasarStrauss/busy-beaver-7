(* SBC7_15322.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15322) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15322_00 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LB0RF_0LA1RE_0RB0RB_0RE0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15322_01 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LB0RF_0LA1RE_0RB0RB_0RE1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15322_02 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LB0RF_0LA1RE_1LF0RB_0RE0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15322_03 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LB0RF_0LA1RE_1LF0RB_0RE1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_15322_04 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LB0RG_1LG1RE_0LF0LE_1LB---_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C G [1] [0] [1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15322_05 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD1RE_0RF0LA_0RC0RG_0LB1RD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15322_06 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD1RE_1RC0LA_0RF0RG_1RD1RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15322_07 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD0RF_0LA1RE_---0RB_0RG0LC_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15322_08 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD0RF_0LA1RE_0LG0RB_0RE0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15322_09 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD0RF_0LA1RE_0LG0RB_0RE0LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15322_10 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LA0LA_0RG0RF_---0RC_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15322_11 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LA0LA_0RG0RF_---0RC_0RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15322_12 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LD0LA_0RC0RF_1RG0RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15322_13 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0LD0LA_0RC0RF_1RG0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15322_14 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_0RE0LA_1LF0RG_0LA1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
