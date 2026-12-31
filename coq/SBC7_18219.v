(* SBC7_18219.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18219) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18219_00 : ~halts (TM_from_str "1RB---_1RC---_1LD0RD_0RF0LE_1LG0LC_0LA0RB_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18219_01 : ~halts (TM_from_str "1RB---_1RC---_1RD1LG_1RE0RD_1LF0RC_0LA0LC_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18219_02 : ~halts (TM_from_str "1RB---_1RC0LB_0LD0RC_0RE1LB_1RF1LC_1LB0RG_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18219_03 : ~halts (TM_from_str "1RB---_1RC0LB_0LD0RE_1LE1LB_1RF0RC_1LB0RG_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_18219_04 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RF_1LE1RD_1RF0LB_0RA0LG_1LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18219_05 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RF_1LE1RD_1RG0LF_0RA0LC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18219_06 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RF_1LE1RD_1RG0LF_0RA0LC_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18219_07 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RF_1LE1RD_1RG0LF_0RA0LG_0LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18219_08 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RF_1LE1RD_1RG0LF_1RB0RG_0LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18219_09 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_1LE1RD_1RF0LB_---1RG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18219_10 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_1LE1RD_1RF0LB_0LC1RG_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_18219_11 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_1LE1RD_1RF0LB_0LD1RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18219_12 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_1LE1RD_1RF0LB_0LE1RG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18219_13 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_1LE1RD_1RF0LB_0RA1RF_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18219_14 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_1LE1RD_1RF0LB_0RC1RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.
