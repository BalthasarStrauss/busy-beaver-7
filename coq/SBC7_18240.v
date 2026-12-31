(* SBC7_18240.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18240) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18240_00 : ~halts (TM_from_str "1RB0LA_1RC1RD_0LD0LE_1RF1LE_0RA0LC_0RG---_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18240_01 : ~halts (TM_from_str "1RB0LB_0LC---_1LD1RC_1RE0LC_1RG0RF_0LD1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18240_02 : ~halts (TM_from_str "1RB0LB_0LC---_1LD1RC_1RE0LC_1RG1RF_1RG0LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18240_03 : ~halts (TM_from_str "1RB0LB_0LC---_1RE0LD_1LC1RB_1RF0RF_1RG1LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18240_04 : ~halts (TM_from_str "1RB0LB_0LC0LD_1RF0LD_1RE1LA_1LA1RC_0RG---_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18240_05 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LA0LC_0RE---_1RF0RA_1LA0RG_1RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E F [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18240_06 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LA0LC_0RE---_1RF0RA_1LA0RG_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E F [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18240_07 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LA0LC_0RE---_1RF0RB_1LA0RG_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E F [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18240_08 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LA0LC_0RE---_1RF0RB_1LA0RG_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E F [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18240_09 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LA0LC_0RE---_1RF0RB_1LA0RG_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E F [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_18240_10 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LA0LC_0RE---_1RF1LA_1LA0RG_1RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_18240_11 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LA0LC_0RE---_1RF1LA_1LA0RG_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18240_12 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LA0LC_0RE---_1RF1LA_1LA0RG_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E F [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18240_13 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LA0LC_0RE---_1RF1LA_1LA0RG_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E F [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18240_14 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RA0LD_1LA0RG_0RF---_1RD1LA_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F D [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.
