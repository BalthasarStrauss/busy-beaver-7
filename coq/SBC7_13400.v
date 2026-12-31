(* SBC7_13400.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13400) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13400_00 : ~halts (TM_from_str "1RB0LC_0LC0RF_0RD1RC_0LE0LB_1LA0RG_1RE---_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13400_01 : ~halts (TM_from_str "1RB0LC_0LC0RF_0RD1RC_0LE0LB_1LA0RG_1RE---_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13400_02 : ~halts (TM_from_str "1RB0LC_0LC0RF_0RD1RC_0LE0LC_1LA0RG_1RE---_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13400_03 : ~halts (TM_from_str "1RB0LC_0LC0RF_0RD1RC_0LE0LC_1LA0RG_1RE---_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13400_04 : ~halts (TM_from_str "1RB0LC_0LC0RF_0RD1RC_0LE0LC_1LA0RG_1RE---_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13400_05 : ~halts (TM_from_str "1RB0LC_0LC0RF_0RD1RC_0LE0LC_1LA0RG_1RE---_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13400_06 : ~halts (TM_from_str "1RB0LC_0LC0RF_0RD1RC_0LE0LC_1LA0RG_1RE---_0RB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13400_07 : ~halts (TM_from_str "1RB0LC_0LC0RF_0RD1RC_0LE0LC_1LA0RG_1RE---_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13400_08 : ~halts (TM_from_str "1RB0LC_0LC0RF_0RD1RC_0LE0LE_1LA0RG_1RE---_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13400_09 : ~halts (TM_from_str "1RB0LC_0LC0RF_0RD1RC_0LE0LE_1LA0RG_1RE---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13400_10 : ~halts (TM_from_str "1RB0LC_0LC0RF_0RD1RC_0LE0LE_1LA0RG_1RE---_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13400_11 : ~halts (TM_from_str "1RB0LC_0LC0RF_0RD1RC_0LE0LE_1LA0RG_1RE---_0RB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13400_12 : ~halts (TM_from_str "1RB0LC_0LC0RF_0RD1RC_0LE0LE_1LA0RG_1RE---_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13400_13 : ~halts (TM_from_str "1RB0LC_0LC0RF_0RD1RC_0LE0LG_1LA0RG_1RE---_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13400_14 : ~halts (TM_from_str "1RB0LC_0LC0RF_0RD1RC_0LE0LG_1LA0RG_1RE---_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
