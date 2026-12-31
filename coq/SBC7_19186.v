(* SBC7_19186.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19186) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_19186_00 : ~halts (TM_from_str "1RB0RG_0LC1RC_1LF0RD_0RE0RA_1RC1RC_1LA0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_19186_01 : ~halts (TM_from_str "1RB0RG_0LC1RD_1LE1LA_0RE---_1LF0RA_0LA1LF_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LD_1RE1RA_0LE---_1RF0LA_0RA1RF_0LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [1] [0;1;1] [1] [1;1;1;0;0;1] [1;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19186_02 : ~halts (TM_from_str "1RB0RG_0LC1RD_1RA1RD_1RE0RA_1LE0LF_0LC1LF_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19186_03 : ~halts (TM_from_str "1RB0RG_0LC1RE_0RF1LD_0LE0RA_1RC0LC_1LD1LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19186_04 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RD1LE_0RF1RF_0RA0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19186_05 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RE1LE_0RF1RF_0RA0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19186_06 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RE1LE_0RF1RF_0RA0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19186_07 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RF1LE_0RF1RF_0RA0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19186_08 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LF1LD_0RB0RA_1RC---_1RG0LF_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19186_09 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LF1RD_1RE0RA_1RC0LE_1LE1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19186_10 : ~halts (TM_from_str "1RB0RG_0LC1RE_1RE1LD_0LE0RA_0RF0LG_1LG0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LE_1LE1RD_0RE0LA_0LF0RG_1RG0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19186_11 : ~halts (TM_from_str "1RB0RG_0LC1RE_1RE1RD_1LE1RE_0RF0LD_0RA0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19186_12 : ~halts (TM_from_str "1RB0RG_0LC1RF_0LE0RD_1LB0RF_1RD0RD_1LC0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19186_13 : ~halts (TM_from_str "1RB0RG_0LC1RF_1LD1RC_1RE0LB_0RA0LB_1LB0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19186_14 : ~halts (TM_from_str "1RB0RG_0LC1RF_1LE0RD_1LB0RF_1RF1RA_1LC0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
