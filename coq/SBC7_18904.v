(* SBC7_18904.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18904) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18904_00 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_0LE---_1LA0LE_1RG1RD_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18904_01 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_0LE---_1LA0LG_1RA1RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18904_02 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_0LE0LB_1LA0LB_1RA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18904_03 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_0LE0LB_1LA0LE_1RA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18904_04 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_0LE0LE_1LA0LB_1RA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18904_05 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_0LE0LE_1LA0LE_1RA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18904_06 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_0LE1RD_1LA0LE_1RA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18904_07 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_0LE1RD_1LA0LE_1RA1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18904_08 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_0LE1RE_1LA0LE_1RA1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18904_09 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RG1LD_0LE---_1LA0LB_1RA1RD_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18904_10 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RG1LD_0LE---_1LA0LB_1RA1RD_0RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18904_11 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RG1LD_0LE---_1LA0LB_1RA1RD_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18904_12 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RG1LD_0LE---_1LA0LB_1RA1RD_1LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18904_13 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RG1LD_0LE---_1LA0LB_1RA1RD_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18904_14 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RG1LD_0LE---_1LA0LE_1RA1RD_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
