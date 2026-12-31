(* SBC7_13296.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13296) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13296_00 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD---_1LE0RF_0LA0LE_0RG1RG_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13296_01 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD---_1LE0RF_0LA0LF_0RG0LD_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13296_02 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD---_1LE0RF_0LA0LF_0RG0LE_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13296_03 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD---_1LE0RF_0LA0LF_0RG0LF_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13296_04 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD---_1LE0RF_0LA0LF_0RG1LA_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13296_05 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD---_1LE0RG_0LG0LF_0LA0RB_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13296_06 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD---_1LE0RG_1LD0LF_0LA0RB_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13296_07 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD---_1LE1LB_0RG0LF_0LA0RE_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13296_08 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD---_1LE1RG_0LG0LF_1RE0RB_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C G [0] [0] [0;1;0] [0] [0;0;1;1;0] [1;0;1;1;0] [0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13296_09 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD0LD_1LE1RB_---0LF_0LA1RG_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13296_10 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD0LE_1LE1RB_0LF0LF_0LA0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13296_11 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD0LE_1LE1RB_0LG0LF_0LA---_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13296_12 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD0LE_1LE1RB_1LG0LF_0LA0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13296_13 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD0LG_1LE1RB_0RB0LF_0LA---_0LG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13296_14 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD0RB_1LE0RE_1RG0LF_0LA---_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
