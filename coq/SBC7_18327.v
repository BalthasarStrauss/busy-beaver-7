(* SBC7_18327.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18327) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_18327_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA1LF_1RA1LF_0RA1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_18327_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA1LF_1RA1LG_0RA1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_18327_02 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA1LF_1RA1RG_0RA1RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_18327_03 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA1LF_1RA1RG_0RA1RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_18327_04 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LA1RF_1RA1RF_0LA1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18327_05 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LE0RA_0RA0LD_1RB1RG_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E E F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18327_06 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LE0RF_0RA0LD_1RB1RG_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E E F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18327_07 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF0LD_1LE0RG_0RA0LD_1RG1RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E E G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_18327_08 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RG0LD_1LA1LF_1RA0LB_0RA---_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_18327_09 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RG0LD_1LA1LF_1RA0LB_0RA---_0LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_18327_10 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RG0LD_1LA1LF_1RA0LB_0RA---_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_18327_11 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RG0LD_1LA1LF_1RA0LB_0RA---_1RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_18327_12 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RG0LD_1LA1LF_1RA0LB_0RE---_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_18327_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RG0LD_1LA1LF_1RA0LB_0RE---_1RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_18327_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RG0LD_1LA1LF_1RA0LC_0RA---_0LB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
