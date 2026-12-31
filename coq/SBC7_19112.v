(* SBC7_19112.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19112) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_19112_00 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LD0LC_1RE0LB_0RA---_1RG1RD_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E G [0] [1] [0;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_19112_01 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LD0LC_1RE0LB_0RA---_1RG1RD_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F D [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_19112_02 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LD0LC_1RE0LB_0RA---_1RG1RD_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E G [0] [1] [0;0;1] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19112_03 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LG0LD_1RA1LE_0RF0LB_1RB0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C D F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19112_04 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LG0LD_1RA1LE_0RF1LG_1RB0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19112_05 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LG1LA_1RA0RE_0LD---_0RB0LF_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19112_06 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RA0LC_0LE---_1RF0LF_0RG0LD_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19112_07 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RF0LD_1RA1LE_0RE0LB_1RB0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19112_08 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RF0LD_1RA1LE_0RE0LB_1RB0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_19112_09 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RF0LD_1RA1LE_0RE0LB_1RB0RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_19112_10 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RF0LD_1RA1LE_0RE0LB_1RB0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_19112_11 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RF0LD_1RA1LE_0RE0LB_1RB1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19112_12 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RF0LD_1RA1LE_0RE0LB_1RB1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19112_13 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RG0LD_1RA1LE_0RE0LF_1LC---_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19112_14 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RG0LD_1RA1LE_0RE0LF_1LC---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.
