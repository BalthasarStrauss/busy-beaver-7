(* SBC7_19113.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19113) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19113_00 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RG0LD_1RA1LE_0RE0LF_1LC---_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19113_01 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LA0LC_1RE1RG_1RC1RF_0RD0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19113_02 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LG0LD_1RA1LE_0RF0LB_1RB0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19113_03 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RA0LD_1RA1LE_0RE0LB_0LF1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19113_04 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RA0LD_1RA1LE_0RE0LB_0LG---_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19113_05 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RA0LD_1RA1LE_0RE0LB_0LG---_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19113_06 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RA0LD_1RA1LE_0RE0LB_0RG---_0LA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19113_07 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RA0LD_1RA1LE_0RE0LB_1LG---_0RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19113_08 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RA0LD_1RA1LE_0RE0LB_1RG---_1LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B A G [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19113_09 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RA0LD_1RA1LE_0RE0LB_1RG---_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19113_10 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RA0LD_1RA1LE_0RF0LG_1RB0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19113_11 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RA0LD_1RA1LE_0RF0LG_1RB0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19113_12 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RA0LD_1RA1LE_0RF1LG_1RB0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19113_13 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RA0LD_1RA1LE_0RF1LG_1RB0LB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19113_14 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RA0LD_1RA1LE_1RF0LB_1RB0LG_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
