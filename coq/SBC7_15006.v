(* SBC7_15006.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15006) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15006_00 : ~halts (TM_from_str "1RB0RF_0RC1LE_0LD1RB_0RE0LF_1LF0RA_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RE_0RD1LB_0LE0RF_1RF0LA_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15006_01 : ~halts (TM_from_str "1RB0RF_0RC1LE_1LB0RD_1RC1LD_1LF---_0LC0LG_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RE_1RB0LD_1LC1RD_1RF---_0RC0RG_1RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15006_02 : ~halts (TM_from_str "1RB0RF_0RC1LE_1LD1RA_0LE1LB_1RB1LD_0LD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15006_03 : ~halts (TM_from_str "1RB0RF_0RC1LE_1LD1RA_0RB0RE_0LA0RG_0LC---_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15006_04 : ~halts (TM_from_str "1RB0RF_0RC1LE_1RD---_1LB0LE_1RF1RD_0RG0LD_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15006_05 : ~halts (TM_from_str "1RB0RF_0RC1LE_1RD1RA_0LB0LG_0LA0RF_0LD0RB_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15006_06 : ~halts (TM_from_str "1RB0RF_0RC1LE_1RD1RA_0LB0LG_0LA1LC_0LD0RB_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15006_07 : ~halts (TM_from_str "1RB0RF_0RC1LE_1RD1RG_0LB1LB_0LA0RB_0LD---_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15006_08 : ~halts (TM_from_str "1RB0RF_0RC1LF_0LD1RA_1RE0LD_1LE0LA_0LC0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15006_09 : ~halts (TM_from_str "1RB0RF_0RC1LF_1RD0LE_0LE1RA_1LC1RE_---1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15006_10 : ~halts (TM_from_str "1RB0RF_0RC1LF_1RD0LE_1LC1RA_1LC1RD_---1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15006_11 : ~halts (TM_from_str "1RB0RF_0RC1LF_1RD0LE_1LC1RA_1LC1RE_---1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15006_12 : ~halts (TM_from_str "1RB0RF_0RC1LF_1RD1RA_1RE0LA_1RF0LE_1LD0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15006_13 : ~halts (TM_from_str "1RB0RF_0RC1LG_0LD0LB_1RE0LE_0RF0LC_1RG---_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15006_14 : ~halts (TM_from_str "1RB0RF_0RC1LG_0LD0LD_1RE0LE_0RF0LC_1RG---_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
