(* SBC7_15672.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15672) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15672_00 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA0LD_0RE1RG_0RB0LC_1RC---_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15672_01 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA0LD_0RE1RG_0RB0LC_1RC---_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15672_02 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA0LD_0RE1RG_0RB0LC_1RC---_0RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15672_03 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA0LD_0RE1RG_0RB0LC_1RC---_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15672_04 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA0LD_0RE1RG_0RB0LC_1RG---_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15672_05 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA0LD_0RE1RG_0RB0LE_1RC---_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15672_06 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA0LD_0RE1RG_0RB0LE_1RC---_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15672_07 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA0LD_0RE1RG_0RB0LE_1RC---_0RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15672_08 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA0LD_0RE1RG_0RB0LE_1RC---_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15672_09 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA0LD_0RE1RG_0RB0LG_1RG---_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15672_10 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA0RD_0RE1RG_0RB0LC_1RG---_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15672_11 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA0RD_0RE1RG_0RB0LC_1RG---_1LE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15672_12 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA0RD_0RE1RG_0RB0LE_1RG---_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15672_13 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA0RD_0RE1RG_0RB0LG_1RG---_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_15672_14 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA0RD_1LE---_0LB0LF_0RG0LE_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1RA0LD_1RE---_0RB0RF_0LG0RE_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B D [1] [0] [0;0;1] [0] [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.
