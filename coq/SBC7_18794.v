(* SBC7_18794.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18794) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_18794_00 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RB_1LE0RA_0LA0LF_1LE0LA_1LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_18794_01 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RB_1LE0RA_0LA0LF_1LF0LA_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_18794_02 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RB_1LE0RA_1LF0LF_0RF0LA_1LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_18794_03 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RB_1LE0RA_1RA0LF_1LF0LA_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_18794_04 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RF_1LE0RA_0LA0LF_1RC0LA_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_18794_05 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RF_1LE0RA_0LA0LF_1RC0LA_1LE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18794_06 : ~halts (TM_from_str "1RB0LG_1RC0LB_1LD1RF_1LB1RE_0LG0RC_---0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18794_07 : ~halts (TM_from_str "1RB0LG_1RC0LC_0RD0RF_1LE1RB_0LB1LA_0LD0RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18794_08 : ~halts (TM_from_str "1RB0LG_1RC0LC_0RD0RF_1LE1RB_0LB1RA_0LD---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18794_09 : ~halts (TM_from_str "1RB0LG_1RC0LC_0RD1LE_1LE0LF_0LB0RF_0RA0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18794_10 : ~halts (TM_from_str "1RB0LG_1RC0LC_0RD1LE_1LE0LF_0LB0RG_0RA---_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18794_11 : ~halts (TM_from_str "1RB0LG_1RC0LC_0RD1LE_1LE1RF_0LB0RG_0RE0LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18794_12 : ~halts (TM_from_str "1RB0LG_1RC0LC_0RD1LF_0RE1RG_1LB---_0LB0LG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18794_13 : ~halts (TM_from_str "1RB0LG_1RC0LC_0RD1LF_1LE0LG_0LB0RG_0LB0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18794_14 : ~halts (TM_from_str "1RB0LG_1RC0LC_0RD1LF_1LE0LG_0RC0RG_0LB0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
