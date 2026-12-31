(* SBC7_15079.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15079) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15079_00 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0RE_1RA0LC_0LB---_0LG0RE_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_15079_01 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1RF_1RC0LE_1LD0LE_1LA1RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F F [1] [1] [0;0;1] [1] [0;0;1;1;0] [1;0;1;1;0] [0;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15079_02 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD0LA_0LE0RA_0LB1LC_1LD---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15079_03 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD0LA_0LE0RA_0LB1LC_1LD---_0RD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15079_04 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD0LA_0LE0RA_1LC0RD_1LD---_0RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15079_05 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD0LA_0LE0RA_1LC1LC_1LD---_0RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15079_06 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD0LA_0LE0RA_1RD1LC_1LD---_0RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15079_07 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD0LA_0LE0RA_1RD1LC_1LD---_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15079_08 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD0LE_0LC---_1LB1LA_0RB1LE_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_15079_09 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD1LC_0LC0RE_0RA1LF_0LG---_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [0;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15079_10 : ~halts (TM_from_str "1RB0RF_1RC1LA_1LD---_---1LE_1LG1LF_1RA0LG_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RA_1RD---_---1RE_1RG1RF_1LA0RG_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15079_11 : ~halts (TM_from_str "1RB0RF_1RC1LA_1LD1LE_1RF0LC_0RD0RA_0LC0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15079_12 : ~halts (TM_from_str "1RB0RF_1RC1LA_1RD0RG_0RE0LD_1LF1RA_0LC0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_15079_13 : ~halts (TM_from_str "1RB0RF_1RC1LA_1RD1RD_0RE0RG_1LF0RC_0LB0LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F G [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15079_14 : ~halts (TM_from_str "1RB0RF_1RC1LA_1RD1RG_0RE0LD_1LF1RA_0LC0RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
