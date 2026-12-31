(* SBC7_18990.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18990) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18990_00 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RE1RA_1RF0RD_0RB1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18990_01 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RE1RA_1RF0RD_0RB1RA_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18990_02 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RE1RA_1RF0RD_0RB1RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18990_03 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RE1RA_1RF0RD_1LG1RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18990_04 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RE1RA_1RF0RF_0RB1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18990_05 : ~halts (TM_from_str "1RB0RE_0LC0RA_---0LD_1RE1LG_0RF1LB_1LG1RD_0LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18990_06 : ~halts (TM_from_str "1RB0RE_0LC0RA_0LD0LD_1RE0LF_1RF---_0RG1LB_1LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18990_07 : ~halts (TM_from_str "1RB0RE_0LC0RA_0LD1RC_0LF0RE_1LB0RG_1RF0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_18990_08 : ~halts (TM_from_str "1RB0RE_0LC0RA_0LD1RC_0LF0RE_1LB0RG_1RF1LG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_18990_09 : ~halts (TM_from_str "1RB0RE_0LC0RA_0LD1RC_0LF0RE_1LB1RG_1RF0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18990_10 : ~halts (TM_from_str "1RB0RE_0LC0RA_0LD1RC_1LF0RE_1LB1RG_1RE---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18990_11 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LF1RD_1RE0LG_0RC1LB_0LD---_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18990_12 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LF1RD_1RE0LG_0RC1LB_0LD---_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18990_13 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LF1RD_1RE0LG_0RC1LB_0LD---_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18990_14 : ~halts (TM_from_str "1RB0RE_0LC0RA_1RB0LD_1RE0LF_1RF---_0RG1LB_1LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.
