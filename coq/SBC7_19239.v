(* SBC7_19239.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19239) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19239_00 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_0RE0LB_1RE0RB_1RA1LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19239_01 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_1LB0LB_1RE0RB_1RA1LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19239_02 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_1LC0LB_1RE0RB_1RA1LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19239_03 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_1LC0LD_1LA---_1RA1RA_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19239_04 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_1LC0LD_1RE0RB_1RA1LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19239_05 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_1LE0LB_1RE0RB_1RA1LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19239_06 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_1RC0LB_1RA0RB_1RA1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19239_07 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_1RC0LB_1RE0RB_1RA1LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19239_08 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_1RE0LB_1RE0RB_1RA1LD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19239_09 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_1RE0LB_1RE0RB_1RA1LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19239_10 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0RD_---1LC_1LA0LB_1RA1RC_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19239_11 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0RD_---1LC_1LA0LB_1RA1RC_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19239_12 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0RD_---1LC_1LA0LB_1RA1RC_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19239_13 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0RD_---1LC_1LA0LE_1RA1RC_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19239_14 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE1RD_---1LE_1LA0LE_1RA1RC_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
