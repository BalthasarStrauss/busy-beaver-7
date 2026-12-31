(* SBC7_18848.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18848) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18848_00 : ~halts (TM_from_str "1RB0RA_1RC0RG_1RD1LC_0LC0RE_0RF1LD_---1LA_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18848_01 : ~halts (TM_from_str "1RB0RA_1RC0RG_1RD1LC_0LC0RE_1RF1LD_---0RG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18848_02 : ~halts (TM_from_str "1RB0RA_1RC0RG_1RD1LE_0LC---_1RA1LF_1RG1RC_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18848_03 : ~halts (TM_from_str "1RB0RA_1RC0RG_1RD1LE_0LC---_1RA1RF_0RG1LF_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18848_04 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LD0RF_---0RE_1RA1LF_0LG0LG_1LE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_18848_05 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LD1RE_---1LE_0RA0LF_0LG0LE_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A E [0] [0] [0;1;1] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18848_06 : ~halts (TM_from_str "1RB0RA_1RC1RE_1LD---_1RA1LE_0LF0RD_0RG1RF_0LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18848_07 : ~halts (TM_from_str "1RB0RA_1RC1RE_1RD1LC_1LB0RF_1LA0LC_1RG1LD_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_18848_08 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD0LC_1LE1LC_1RA1RG_---0RE_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [0] [1] [1;1;0] [1] [0;1;1;0;0;1] [0;1;1;0;1;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110010 d1=110110 d1a=1 *)
Lemma sbc7_18848_09 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD0LC_1LE1LC_1RF1RG_---0RG_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G A [1] [0] [0;1;1] [0] [1;1;0;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18848_10 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD1LD_1RA1LE_0RE0LC_1LA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_18848_11 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD1RD_0LA1LE_---0LC_0LG0RG_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [1;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18848_12 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD1RG_1RA1LE_0LC0LC_1LD0RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18848_13 : ~halts (TM_from_str "1RB0RA_1RC1RF_1RD0LG_1RE0RA_0LF---_1LA0LC_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18848_14 : ~halts (TM_from_str "1RB0RA_1RC1RF_1RD1LC_0LC0RE_1RB1LD_1LA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
