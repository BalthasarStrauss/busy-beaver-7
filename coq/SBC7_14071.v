(* SBC7_14071.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14071) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14071_00 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RD_1LA0RF_0LA1RF_1LA0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14071_01 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RD_1LA0RF_0LA1RF_1LA1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14071_02 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RD_1LA0RF_0LA1RF_1LA1RG_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14071_03 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RD_1RE0RF_0LA1RF_1LA0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14071_04 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RD_1RE0RF_0LA1RF_1LA1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14071_05 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RD_1RE0RF_0LA1RF_1LA1RG_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14071_06 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RD_1RE0RG_0LA1RF_1LA---_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14071_07 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RE_0LE0RF_0LA1RF_1LA0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14071_08 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RE_1RE0RF_0LA1RF_1LA0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14071_09 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RE_1RE0RF_0LA1RF_1LA1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14071_10 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RF_0LE---_0LA1LE_0RG0RB_1LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14071_11 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RF_0LE0RF_0LA1RF_1LA0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14071_12 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RF_0LE0RF_0LA1RF_1LA1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14071_13 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RF_1LA0RF_0LA1RD_1LA0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14071_14 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RF_1LA0RF_0LA1RD_1LA1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
