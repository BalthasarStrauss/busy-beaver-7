(* SBC7_20414.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20414) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20414_00 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1LC_0RE1LG_1LF---_1RF1LB_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20414_01 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD---_1LF0LE_0LC1LD_1RA0RE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20414_02 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RA_1LE1RD_1LB1LF_0LC0LE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LA_1RE1LD_1RB1RF_0RC0RE_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20414_03 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1LC_0LD1RE_0LF0RA_---1LB_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20414_04 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1LC_0LD1RE_0LF0RA_---1LB_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20414_05 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1LC_0LD1RE_0LF1LA_---1LB_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20414_06 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1LC_1RE0RG_0LB0RA_---1LB_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20414_07 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1LC_1RE0RG_1LB0RA_---1LB_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20414_08 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1LC_1RE1RG_1LB---_0LE0RF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20414_09 : ~halts (TM_from_str "1RB1RG_1RC0LG_0LD0LF_1LF0RE_0RD---_0RA0LA_1LB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20414_10 : ~halts (TM_from_str "1RB1RG_1RC0LG_0RD0RA_1LC0LE_1LF---_1LB0LD_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20414_11 : ~halts (TM_from_str "1RB1RG_1RC0LG_1LD0RA_0LE0LD_1RF1RC_0RB---_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20414_12 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD0RA_1RF0LE_1LD1RE_---1RA_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20414_13 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LC0LD_1RF0LE_1LD1RE_1RB1RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20414_14 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LC0LD_1RF0LE_1LD1RF_1LD1RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
