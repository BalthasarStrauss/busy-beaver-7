(* SBC7_17285.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17285) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17285_00 : ~halts (TM_from_str "1RB1RG_0RC1LE_1LD1RF_0RB0RG_0LF0RA_1RB0LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_17285_01 : ~halts (TM_from_str "1RB1RG_0RC1LE_1LD1RF_1LB0LF_0LF0LA_0RA0LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RE_1RD1LF_1RB0RF_0RF0RA_0LA0RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B F [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17285_02 : ~halts (TM_from_str "1RB1RG_0RC1LE_1RD0LE_1LC0RA_1LF1RD_1RF1RC_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17285_03 : ~halts (TM_from_str "1RB1RG_0RC1LE_1RD0LE_1LC1RA_1LC1RF_1LC0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17285_04 : ~halts (TM_from_str "1RB1RG_0RC1LE_1RD1RE_1LE1RA_1RC0LF_1LC0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E E A [1] [1] [0;0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17285_05 : ~halts (TM_from_str "1RB1RG_0RC1LF_0LD0RA_1LE---_1RA0LF_1LC0LG_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17285_06 : ~halts (TM_from_str "1RB1RG_0RC1LF_0LD1RA_0RE0LD_1LF0RB_0LA0RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17285_07 : ~halts (TM_from_str "1RB1RG_0RC1LF_0LD1RA_1RE0LD_1LE0RB_0LA0RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17285_08 : ~halts (TM_from_str "1RB1RG_0RC1LF_0RD---_1LE0RF_1LA0RB_0RA1RE_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17285_09 : ~halts (TM_from_str "1RB1RG_0RC1LF_0RD0RB_1LE1RE_1RB1LA_---0LG_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17285_10 : ~halts (TM_from_str "1RB1RG_0RC1LF_1LD---_1RE1LF_0RA0LB_0LD0RE_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17285_11 : ~halts (TM_from_str "1RB1RG_0RC1LF_1LD0LE_0LE0RA_1RF1LF_0LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RF_1RD0RE_0RE0LA_1LF1RF_0RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17285_12 : ~halts (TM_from_str "1RB1RG_0RC1LF_1LD1RA_0RE0RB_1RC0LE_0LA0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17285_13 : ~halts (TM_from_str "1RB1RG_0RC1LF_1LD1RB_0LE---_1RB1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RF_1RD1LB_0RE---_1LB1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17285_14 : ~halts (TM_from_str "1RB1RG_0RC1LF_1LD1RE_0LE0RB_1RB0LB_0RE0RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
