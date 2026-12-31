(* SBC7_18630.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18630) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18630_00 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RA0LD_0LB1RB_0RA1RF_1RG0RC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18630_01 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RB1LD_0RE1RA_1RF0LB_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18630_02 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RC1LD_0RA1RF_0RF0RG_0LB0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18630_03 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RC1LD_0RA1RF_0RF0RG_0LB0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18630_04 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RC1LD_0RA1RF_0RF0RG_0LB0RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18630_05 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RC1LD_0RA1RF_0RF1RG_0LB0RA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18630_06 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RC1LD_1RA1RG_0RG0RF_0LB---_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18630_07 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RC1LD_1RA1RG_0RG0RF_0LB---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18630_08 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RE0LD_0LB0RD_0RA1RF_0RG---_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [0] [1;0] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18630_09 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RE0LD_0LB0RG_0RA1RF_0RG---_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [0] [1;0] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_18630_10 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RE0LD_0LB1LC_0LE1RF_0RG---_0RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [0] [1;0] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18630_11 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RE0LD_0LB1LC_0RA1RF_0RG---_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [0] [1;0] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_18630_12 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RE0LD_0LB1LC_0RA1RF_0RG---_0RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [0] [1;0] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18630_13 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RE0LD_0LB1RB_0RA1RF_1RA0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_18630_14 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RE0LD_0LB1RB_0RA1RF_1RA0RG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.
