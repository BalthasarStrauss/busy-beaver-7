(* SBC7_17347.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17347) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17347_00 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD0LA_0LE0RA_1LC0LF_0RD1LC_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_17347_01 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD0LE_0LC---_1LA1LB_1RG1LD_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_17347_02 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD0LE_0LC0RA_1LB1LC_0RA1LE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17347_03 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD0RE_0LE0LD_1LA1LD_0RB---_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_17347_04 : ~halts (TM_from_str "1RB1RG_1RC0RG_0LD---_1LE1LD_1RF0LB_0RA0RA_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F B [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17347_05 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD0RA_0RF0LE_1LD0LC_0RC1LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17347_06 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD0RA_0RF0LE_1LD0LE_0RC1LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17347_07 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD1LA_1LF1LE_1LC0LD_0RF1RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LG_1RD1RA_1RF1RE_1RC0RD_0LF1LB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_17347_08 : ~halts (TM_from_str "1RB1RG_1RC0RG_1RD0LA_1LE1LC_1LC0LF_---1LB_1RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [1] [1] [0;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_17347_09 : ~halts (TM_from_str "1RB1RG_1RC1LA_0LD0RF_0LE1LD_1RF1LE_0RA0LF_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17347_10 : ~halts (TM_from_str "1RB1RG_1RC1LB_0RD1LE_1LB1RE_0RF0LB_0RA0RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17347_11 : ~halts (TM_from_str "1RB1RG_1RC1LB_0RD1LE_1LD1RE_0RF0LB_0RA0RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17347_12 : ~halts (TM_from_str "1RB1RG_1RC1LB_0RD1LG_1RE1LF_1LD---_0RA0RF_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17347_13 : ~halts (TM_from_str "1RB1RG_1RC1LB_1RD0RE_0LB0RF_0LF1LD_0RC1RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17347_14 : ~halts (TM_from_str "1RB1RG_1RC1LB_1RD0RE_0LB0RF_1RD1LD_0RC1RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
