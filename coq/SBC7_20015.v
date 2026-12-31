(* SBC7_20015.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20015) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20015_00 : ~halts (TM_from_str "1RB1RA_1LC0RD_1RD0LD_0RE0LA_0LC1RF_0RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20015_01 : ~halts (TM_from_str "1RB1RA_1LC0RD_1RD0LD_0RE0LA_0LC1RF_0RB1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20015_02 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LF_1RA0LB_0RE0LG_1RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20015_03 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LF_1RA0LB_0RE0LG_1RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20015_04 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LF_1RA0LB_0RE1LG_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20015_05 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LF_1RA0LB_0RE1LG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20015_06 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LF_1RA0LB_0RE1LG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20015_07 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LF_1RA0LB_1RF0LG_1RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20015_08 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LF_1RA0LB_1RF0LG_1RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20015_09 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LF_1RA0LG_0RE1LE_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20015_10 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LF_1RA1LF_1RF0LG_1RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20015_11 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LF_1RA1LF_1RF0LG_1RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_20015_12 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LG_1RF0LB_1RB0RA_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_20015_13 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LG_1RF0LB_1RB0RA_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_20015_14 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LG_1RF0LB_1RB0RA_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
