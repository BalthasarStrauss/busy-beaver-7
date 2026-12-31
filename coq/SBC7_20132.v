(* SBC7_20132.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20132) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20132_00 : ~halts (TM_from_str "1RB1RD_0LC---_1RD0LD_0RE0RG_1LF1RC_0LC1LA_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_20132_01 : ~halts (TM_from_str "1RB1RD_0LC---_1RD1LD_0RE0LD_1LB1RF_1LE1RG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_20132_02 : ~halts (TM_from_str "1RB1RD_0LC---_1RD1LD_0RE0LD_1LB1RF_1RG0LE_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20132_03 : ~halts (TM_from_str "1RB1RD_0LC---_1RF0LD_0RE0LD_1LB1RC_0RA1LG_0LG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20132_04 : ~halts (TM_from_str "1RB1RD_0LC---_1RF0LD_0RE0LG_1LB1RC_0RA1LD_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20132_05 : ~halts (TM_from_str "1RB1RD_0LC---_1RF0LD_0RE0LG_1LB1RC_0RA1LF_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_20132_06 : ~halts (TM_from_str "1RB1RD_0LC---_1RF0LD_0RE0LG_1LB1RC_0RA1RD_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_20132_07 : ~halts (TM_from_str "1RB1RD_0LC---_1RF0LD_0RE0LG_1LB1RC_0RA1RD_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_20132_08 : ~halts (TM_from_str "1RB1RD_0LC---_1RF0LD_0RE0LG_1LB1RC_0RA1RG_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_20132_09 : ~halts (TM_from_str "1RB1RD_0LC---_1RF0LD_0RE0LG_1LB1RC_0RA1RG_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20132_10 : ~halts (TM_from_str "1RB1RD_0LC---_1RF0LD_0RE1LB_1LB1RC_0RA1LG_0LG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20132_11 : ~halts (TM_from_str "1RB1RD_0LC---_1RF0LD_0RE1LG_1LB1RC_0RA1LD_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20132_12 : ~halts (TM_from_str "1RB1RD_0LC---_1RF0LD_0RE1LG_1LB1RC_0RA1LF_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20132_13 : ~halts (TM_from_str "1RB1RD_0LC---_1RF0LD_0RE1LG_1LB1RC_0RA1LF_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20132_14 : ~halts (TM_from_str "1RB1RD_0LC---_1RF0LD_1LE0RG_1LC0LB_1LC1LA_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC---_1LF0RD_1RE0LG_1RC0RB_1RC1RA_1LF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
