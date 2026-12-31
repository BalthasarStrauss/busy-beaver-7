(* SBC7_18204.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18204) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18204_00 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LB_1LA0RB_1RC0RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18204_01 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LB_1LA0RB_1RC0RG_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18204_02 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LB_1LA0RE_1RC0RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18204_03 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LB_1LA0RE_1RC0RG_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18204_04 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LB_1LC0RB_1RC0RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18204_05 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LB_1LC0RE_1RC0RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18204_06 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LE_1LC0RB_1RC0RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18204_07 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LE_1LC0RE_1RC0RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18204_08 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LE_1LC0RG_1RC1RD_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18204_09 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LE_1LC0RG_1RC1RD_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18204_10 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_1LE0RA_1LC0LD_0RC0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18204_11 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_1LE0RC_1LC0LD_0RC0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_18204_12 : ~halts (TM_from_str "1RB---_1LC0RF_1RC0LD_0LE1LC_1RF1RE_1RG0LB_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_18204_13 : ~halts (TM_from_str "1RB---_1LC0RF_1RC0LD_0LE1LC_1RF1RE_1RG0RB_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_18204_14 : ~halts (TM_from_str "1RB---_1LC0RF_1RC0LD_0LE1LC_1RF1RE_1RG1LC_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
