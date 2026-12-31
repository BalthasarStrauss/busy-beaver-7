(* SBC7_20409.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20409) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20409_00 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD1RF_1LB1RE_0LG0RC_---0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20409_01 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD1RF_1LB1RE_1LA0RC_---0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_20409_02 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LC0RD_1RE1LE_0LF0RA_1LD0LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RC_0RC0LD_1LE1RE_0RF0LA_1RD0RF_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20409_03 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD0RA_1LE1RD_1RG0LF_---0LD_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20409_04 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD0RA_1LE1RD_1RG1LF_---0RB_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_20409_05 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD0RF_1LE1RD_1RA0LF_0RA0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_20409_06 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD0RG_1LE1RD_1RA0LF_---0LC_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20409_07 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD1LF_1RG1LE_1LC0RC_0RA---_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RC_0RD1RF_1LG1RE_1RC0LC_0LA---_0LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=110101 d1=111101 d1a=111 *)
Lemma sbc7_20409_08 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD1RE_1RA0LE_0RA0LF_1RG0RF_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E E A [0] [1] [0;0;1] [1] [1;1;0;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=110101 d1=111101 d1a=111 *)
Lemma sbc7_20409_09 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD1RE_1RA0LE_0RA1LF_0LC0RA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E E A [0] [1] [0;0;1] [1] [1;1;0;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20409_10 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD0RF_1LE1RB_0LB0LA_0LD---_0RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20409_11 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD0RF_1LE1RB_0LB0RA_0LD---_0LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20409_12 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD1LE_1LA---_1LF0LC_1RA0RC_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20409_13 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD1LE_1LE0LF_0LB0RA_0RA0RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20409_14 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD1LE_1LE0LF_0LB0RG_0RA---_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
