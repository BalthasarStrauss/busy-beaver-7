(* SBC7_17242.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17242) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17242_00 : ~halts (TM_from_str "1RB1RG_0LC0RE_0RF0RD_1LA---_1LF1RC_1LA0RG_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17242_01 : ~halts (TM_from_str "1RB1RG_0LC0RE_0RF1RD_0RE---_1LF1RC_1LA0RD_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17242_02 : ~halts (TM_from_str "1RB1RG_0LC0RE_0RF1RD_0RE---_1LF1RC_1LA0RG_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17242_03 : ~halts (TM_from_str "1RB1RG_0LC0RE_0RF1RD_1RE---_1LF1RC_1LA0RG_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17242_04 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0LD_0RB0LC_1RF---_1LC0RD_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17242_05 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0LD_0RB0LD_1RF---_1LC0RD_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17242_06 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0LD_0RB0LD_1RF---_1LD0RD_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17242_07 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0LD_0RB0LF_1RF---_1LC0RD_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17242_08 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0LD_0RB1LA_1RF---_1LC0RD_1RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A D E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17242_09 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0LD_0RB1RB_1RF---_1LC0RD_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17242_10 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0LD_0RE1RB_1RF---_1LG0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17242_11 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0LD_0RE1RF_1RF---_1LG0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17242_12 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0RD_0RB0LD_1RF---_1LD0RD_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17242_13 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0RD_0RB0RA_0RF---_1RD0LB_0RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E A [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17242_14 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0RD_0RE---_1LC1RF_0RC0LG_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
