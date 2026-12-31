(* SBC7_20083.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20083) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20083_00 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RF0LD_0RE0LG_1LB---_0RA0RF_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20083_01 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RF0LD_0RE0LG_1LB---_0RA0RF_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20083_02 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RF0LD_0RE0LG_1LB---_0RA0RF_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20083_03 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RF0LD_0RE0LG_1LB---_0RA0RF_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20083_04 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RF0LD_0RE0LG_1LB---_0RA0RG_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20083_05 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RF0LD_0RE0LG_1LB---_0RA0RG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20083_06 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RF0LD_0RE0LG_1LB---_0RA0RG_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20083_07 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RF0LD_0RE0LG_1LB---_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20083_08 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RF0LD_0RE1LB_1LB---_0RA0LG_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20083_09 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RF0LD_0RE1LB_1LB---_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20083_10 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RF0LD_1RE1LB_1LB---_0RA1LG_0RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20083_11 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RF0LD_1RE1LB_1LB0RG_0RA1LE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20083_12 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RG0LD_1RE0LF_1LB---_0RE0RB_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20083_13 : ~halts (TM_from_str "1RB1RC_0LC0RD_1RG0LD_1RE0LF_1LB---_0RE1RG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20083_14 : ~halts (TM_from_str "1RB1RC_0LC0RE_0LE0RD_1LB---_1RF0RG_1RA0RA_1LB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
