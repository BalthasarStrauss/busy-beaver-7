(* SBC7_20418.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20418) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20418_00 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0RA_0RC1RE_---1LF_1LG0LF_1RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20418_01 : ~halts (TM_from_str "1RB1RG_1RC0RD_1RD---_0LD1LE_1LF0LD_1RA0RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_20418_02 : ~halts (TM_from_str "1RB1RG_1RC0RD_1RD---_0LE0LA_1LA0LF_0RA1LE_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20418_03 : ~halts (TM_from_str "1RB1RG_1RC0RD_1RD1RF_0LD1LE_1LB0LD_---0RA_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20418_04 : ~halts (TM_from_str "1RB1RG_1RC0RD_1RD1RF_0LD1LE_1LB0LD_---1LA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20418_05 : ~halts (TM_from_str "1RB1RG_1RC0RD_1RD1RG_0LD1LE_1LB0LF_---1LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_20418_06 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD0RF_0LE1LD_1RF1LE_0RA0LF_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20418_07 : ~halts (TM_from_str "1RB1RG_1RC0RE_0RD1RG_1LA---_0LE1LF_1LB0LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20418_08 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD---_1LF0LE_0LE1LD_1RA0RE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20418_09 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD0LE_0RF0RE_0RF1RD_1LG1RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_20418_10 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD0LE_1RB0RE_0RF1RE_1LG1RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20418_11 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD0RA_0LE0LD_0RF1RC_1LB0RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20418_12 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD0RA_0LF0RE_0RC1LD_1LB0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20418_13 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD0RA_0LF1LB_0RC0LE_1LB0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20418_14 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD0RA_0LF1RB_0RC0LE_1LB0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
