(* SBC7_18105.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18105) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_18105_00 : ~halts (TM_from_str "1RB---_0LC0RD_1RF0RD_1LE1RF_0LB0RC_1RF1RG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_18105_01 : ~halts (TM_from_str "1RB---_0LC0RE_0RD1LC_0LF1LE_0LB0LB_1RF1RG_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F G [1] [0] [1] [0] [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0001 d1a=01 *)
Lemma sbc7_18105_02 : ~halts (TM_from_str "1RB---_0LC0RE_1LG1LD_1LA1LB_1RG1RF_0RB0RC_0LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [0;1] [1] [1;0;0;1] [0;0;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18105_03 : ~halts (TM_from_str "1RB---_0LC0RE_1RF0LD_1RE0LF_0RB0LA_0RG1LG_1LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E D [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_18105_04 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RD_1LE0RE_1RF0LB_1RB1RG_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F B [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18105_05 : ~halts (TM_from_str "1RB---_0LC0RF_1LE0RD_0RE1LA_1RF0LB_1LC1RG_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C G [0] [1] [1] [1] [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_18105_06 : ~halts (TM_from_str "1RB---_0LC0RG_0RA1LD_0LE0RB_1LF1RE_1RB0LA_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18105_07 : ~halts (TM_from_str "1RB---_0LC0RG_1LE1RD_0RB0RA_1RB1LF_0LC1LD_1RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18105_08 : ~halts (TM_from_str "1RB---_0LC0RG_1LE1RD_0RB0RA_1RB1LF_0LC1LD_1RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18105_09 : ~halts (TM_from_str "1RB---_0LC0RG_1LE1RD_0RB0RA_1RB1LF_0RG1LD_1RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18105_10 : ~halts (TM_from_str "1RB---_0LC0RG_1RD0LC_1RE1RC_1LF0RA_1RF0LG_0RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18105_11 : ~halts (TM_from_str "1RB---_0LC0RG_1RD0LD_0RE0RB_1LB1RF_0RB1RA_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18105_12 : ~halts (TM_from_str "1RB---_0LC0RG_1RD0LD_0RE1RD_1LB1RF_0RB1RA_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18105_13 : ~halts (TM_from_str "1RB---_0LC0RG_1RD0LD_0RE1RG_1LB1RF_0RB1RA_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18105_14 : ~halts (TM_from_str "1RB---_0LC0RG_1RD0LD_0RE1RG_1LB1RF_0RB1RA_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
