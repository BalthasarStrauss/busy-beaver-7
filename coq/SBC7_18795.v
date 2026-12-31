(* SBC7_18795.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18795) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18795_00 : ~halts (TM_from_str "1RB0LG_1RC0LC_0RD1LF_1LE1RG_0LB0RC_0RB0LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18795_01 : ~halts (TM_from_str "1RB0LG_1RC0LC_0RD1LF_1RE1RG_1LF---_0LB0LG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_18795_02 : ~halts (TM_from_str "1RB0LG_1RC0LC_1LD0RA_0RG0LE_1LB1LF_0RB---_1LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_18795_03 : ~halts (TM_from_str "1RB0LG_1RC0LD_1RD---_1LE1RA_0LG0LF_1LD0LE_0RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RD_1LD---_1RE1LA_0RG0RF_1RD0RE_0LC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1] [0] [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18795_04 : ~halts (TM_from_str "1RB0LG_1RC0LE_0LC1RD_1RE---_1LF0RB_0RG0LA_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18795_05 : ~halts (TM_from_str "1RB0LG_1RC0LE_0LC1RD_1RE---_1LF0RB_0RG0LA_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18795_06 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD0RC_1LB0RE_1RC1LF_0RA0LG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18795_07 : ~halts (TM_from_str "1RB0LG_1RC0LF_0RD0RB_1LE0RA_0LB0RC_1LE0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18795_08 : ~halts (TM_from_str "1RB0LG_1RC0LF_0RD1LA_1LE1RG_0LB---_0RD1RE_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18795_09 : ~halts (TM_from_str "1RB0LG_1RC0LG_0LC1RD_1RE---_1LF0RB_0RG0LA_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18795_10 : ~halts (TM_from_str "1RB0LG_1RC0LG_0LC1RD_1RE---_1LF0RB_0RG0LA_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18795_11 : ~halts (TM_from_str "1RB0LG_1RC0RB_0LD0RA_0RB1RE_1LF---_0LE0LA_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18795_12 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD0RG_1LE1LF_0RE0LF_1LA---_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18795_13 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD1LB_1LE1RA_0LF---_0LA0LA_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18795_14 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD1LB_1LE1RA_0LF---_1RE0LA_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.
