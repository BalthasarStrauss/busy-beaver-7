(* SBC7_13043.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13043) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13043_00 : ~halts (TM_from_str "1RB---_1RC1RD_0RD1LF_1LE0LF_0LB1RD_0RA0RG_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13043_01 : ~halts (TM_from_str "1RB---_1RC1RD_0RD1RD_0RE0LE_1LF0LA_0LG0RG_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13043_02 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0LG_0LC0LE_1RB1LF_0LB1LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1RD0RG_0RC0RE_1LB1RF_0RB1RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13043_03 : ~halts (TM_from_str "1RB---_1RC1RD_1RD0RB_0LE1RF_1RB0LD_1LE1RG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13043_04 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1LB_1RE1LD_1RA0LF_0RA0RG_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13043_05 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1RG1RE_0RF1LE_0LD0LC_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13043_06 : ~halts (TM_from_str "1RB---_1RC1RF_1RD1LG_0RE0LF_1LF0RF_0LC1LA_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1LD1RG_0LE0RF_1RF0LF_0RC1RA_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_13043_07 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1RG_1RC1LE_1RE0LF_1LC0RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_13043_08 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RF_1RC0LE_1LC0LD_1LA0RD_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LF_1LC0RE_1RC0RD_1RA0LD_1LB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13043_09 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RE_0RF0LC_1LD0RB_1RA0LF_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13043_10 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RE_1RF0LC_1LD0RB_0LA0RF_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13043_11 : ~halts (TM_from_str "1RB0LA_0LB1LC_1RD0RF_1LA0RE_1RC1RF_0RD0LG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13043_12 : ~halts (TM_from_str "1RB0LA_0LC---_0LD1LC_1RD1RE_0RA0LF_0RG1RF_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13043_13 : ~halts (TM_from_str "1RB0LA_0LC---_0LD1LC_1RD1RE_0RA0RF_1RG0RG_1RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13043_14 : ~halts (TM_from_str "1RB0LA_0LC---_0LD1LC_1RE1RG_1RF0RD_1RA1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
