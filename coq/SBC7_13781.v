(* SBC7_13781.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13781) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13781_00 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LD1RD_0RF0LE_1RA1LD_1RC0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13781_01 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LD1RG_---1LE_1LB0LF_0RG0LB_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_1RD1LG_---1RE_1RB0RF_0LG0RB_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G B D [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13781_02 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0LD_1LB1RE_0RC0RF_1LG0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13781_03 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0LD_1LB1RE_0RC0RF_1RE0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_13781_04 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_0RE1RG_0LF---_1LB---_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13781_05 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LB1RE_0RA0RF_0LF1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13781_06 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LB1RE_0RA0RF_1RG---_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13781_07 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LB1RE_0RA1RF_0LG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13781_08 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LB1RE_1LF0RF_1RC1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13781_09 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LE1RG_1RC1RF_---1LB_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13781_10 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RF_1LB1RE_0RA0RB_1RD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E F [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_13781_11 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RF_1LB1RE_0RA0RG_0RD---_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_13781_12 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD1RF_1LB1RE_0RA1RG_0LF0RC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13781_13 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RE_1LA0RC_---0RF_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13781_14 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RE_1LA0RC_---0RF_1RA1RG_1RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
