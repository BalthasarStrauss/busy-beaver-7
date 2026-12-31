(* SBC7_20079.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20079) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_20079_00 : ~halts (TM_from_str "1RB1RC_0LC---_0LD1LC_1RE0LE_0RF0RD_0LA1RG_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_0RD1RC_1LE0RE_0LF0LD_0RA1LG_1LC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20079_01 : ~halts (TM_from_str "1RB1RC_0LC---_0LD1RD_0RE0RB_1LF1RG_0LA0RD_0RF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20079_02 : ~halts (TM_from_str "1RB1RC_0LC---_0LD1RD_0RE0RB_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20079_03 : ~halts (TM_from_str "1RB1RC_0LC---_0LD1RD_0RE0RB_1LF1RG_0LA0RD_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20079_04 : ~halts (TM_from_str "1RB1RC_0LC---_0RE0RD_0LE0RC_1LF1RG_0LG1LA_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20079_05 : ~halts (TM_from_str "1RB1RC_0LC---_0RE0RD_1RC0RA_1RF0LG_0LG1RD_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20079_06 : ~halts (TM_from_str "1RB1RC_0LC---_0RE0RD_1RC0RA_1RF0LG_1LE1RD_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20079_07 : ~halts (TM_from_str "1RB1RC_0LC---_0RG1LD_0LE0RA_1RF0LC_0RA1LC_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20079_08 : ~halts (TM_from_str "1RB1RC_0LC---_0RG1LD_0LE0RA_1RF0LC_0RA1LF_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20079_09 : ~halts (TM_from_str "1RB1RC_0LC---_0RG1LD_0LE0RF_1RF0LC_0RA1LF_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20079_10 : ~halts (TM_from_str "1RB1RC_0LC---_1RE0RD_1LE1RE_0RF0RC_1RA0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20079_11 : ~halts (TM_from_str "1RB1RC_0LC---_1RF1LD_1LE1RE_0LC0LC_0RG0RF_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20079_12 : ~halts (TM_from_str "1RB1RC_0LC---_1RF1LD_1LE1RE_0LC0LC_0RG0RF_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_20079_13 : ~halts (TM_from_str "1RB1RC_0LC---_1RF1LD_1LE1RE_0LC0LC_1RG0RF_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_20079_14 : ~halts (TM_from_str "1RB1RC_0LC---_1RF1RD_1RE0RA_1LF0RC_1LG0LG_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.
