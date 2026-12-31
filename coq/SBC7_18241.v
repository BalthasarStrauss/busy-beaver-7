(* SBC7_18241.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18241) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18241_00 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LA0LD_1LA0RG_0RF---_1RD0RB_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F D [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18241_01 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LA0LD_1LA0RG_0RF---_1RD1LA_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F D [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18241_02 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LA0LD_1LA0RG_0RF---_1RD1LA_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F D [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_18241_03 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LA0LD_1LA0RG_0RF---_1RD1LA_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_18241_04 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD1RC_1RF0LE_0RF0LB_1RA1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18241_05 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD1RC_1RF0LE_0RF0LG_1RA1RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18241_06 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD1RC_1RF0LE_1RA0RF_0LB1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18241_07 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD1RC_1RG0LE_0RF0LB_1RA---_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18241_08 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD1RC_1RG0LE_0RF0LB_1RA---_0RF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18241_09 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD1RC_1RG0LE_0RF0LG_1RA---_0LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18241_10 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD1RC_1RG0LE_1RA0RF_0LB---_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18241_11 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD1RC_1RG0LE_1RA0RF_0LB---_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18241_12 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD1RC_1RG0LE_1RA0RF_0LB---_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18241_13 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD1RC_1RG0LE_1RA0RF_0LG---_0LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18241_14 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LE1RD_1LE1RF_1RD0LF_0RG0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.
