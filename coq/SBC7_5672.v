(* SBC7_5672.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5672) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5672_00 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LC1RD_0RE0LF_1LF1RG_0LB---_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5672_01 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LC1RD_0RE0LF_1LF1RG_0LB---_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5672_02 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LC1RD_0RE0LF_1LF1RG_0LB---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5672_03 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LC1RD_0RE0LF_1LF1RG_0LB---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5672_04 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LC1RD_0RE0LF_1LF1RG_0LB---_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5672_05 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LC1RD_0RE0LF_1LF1RG_0LB---_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5672_06 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LC1RD_0RE0LF_1LF1RG_0LB---_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5672_07 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LC1RD_0RE0LF_1LF1RG_0LB---_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5672_08 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LC1RD_0RE0LF_1LF1RG_0LB---_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5672_09 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LC1RD_0RE0LF_1LF1RG_0LB---_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5672_10 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LC1RD_0RE0LF_1LF1RG_0LB---_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5672_11 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LD---_0RF1LE_1RF1LA_0LB0RG_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5672_12 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LD---_0RF1LE_1RF1LA_0LB0RG_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5672_13 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LD---_0RF1LE_1RF1LA_0LB0RG_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5672_14 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LD---_0RF1LE_1RF1LA_0LB0RG_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
