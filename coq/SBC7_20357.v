(* SBC7_20357.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20357) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_20357_00 : ~halts (TM_from_str "1RB1RG_0LC1RF_1LF1LD_0LE0RA_1LB---_0RD0RE_0LB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20357_01 : ~halts (TM_from_str "1RB1RG_0LC1RG_1LE0RD_0RB0LG_0LF---_1RD0LA_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20357_02 : ~halts (TM_from_str "1RB1RG_0LC1RG_1LE0RD_0RB1LE_0LF---_1RD0LA_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_20357_03 : ~halts (TM_from_str "1RB1RG_0LC1RG_1RF0LD_1LE0RC_1LC0LB_1LC0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LG_1LF0RD_1RE0LC_1RC0RB_1RC0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20357_04 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0LB_0LD1LE_1LF0LC_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20357_05 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0LB_0LD1LE_1LF0LD_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20357_06 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0LB_0LD1LE_1LF0LD_1RA1LF_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20357_07 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0LC_0LD1LE_1LF0LC_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20357_08 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0LC_0LD1LE_1LF0LD_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20357_09 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0LC_1LE0LF_1RF1LC_0RA0RF_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_20357_10 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0LC_1LE0LF_1RF1LC_0RA0RF_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20357_11 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0LD_0LD1LE_1LF0LC_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20357_12 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0LD_0LD1LE_1LF0LC_1RA0RD_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20357_13 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0LD_0LD1LE_1LF0LD_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20357_14 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0LD_1LE0LF_1RF1LC_0RA0RF_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.
