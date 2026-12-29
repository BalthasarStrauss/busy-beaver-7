(* SBC7_5063.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5063) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5063_00 : ~halts (TM_from_str "1RB0RB_1RC1RD_0LB---_1RE0RA_0LF0LF_0LG1LF_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5063_01 : ~halts (TM_from_str "1RB0RB_1RC1RD_0LB---_1RE0RA_0LF0LF_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5063_02 : ~halts (TM_from_str "1RB0RB_1RC1RD_0LB---_1RE0RA_0LF0LF_0LG1LF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5063_03 : ~halts (TM_from_str "1RB0RB_1RC1RD_0LB0RG_0LE---_1LF1RE_1RA0LE_0RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5063_04 : ~halts (TM_from_str "1RB0RB_1RC1RD_0LB0RG_1LE---_1RA0LF_1LE0RC_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5063_05 : ~halts (TM_from_str "1RB0RB_1RC1RD_0LB0RG_1LE---_1RA0LF_1LE1LF_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5063_06 : ~halts (TM_from_str "1RB0RB_1RC1RD_0LB0RG_1LE---_1RA0LF_1LE1RC_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5063_07 : ~halts (TM_from_str "1RB0RB_1RC1RD_0LB0RG_1LE---_1RA0LF_1LE1RD_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5063_08 : ~halts (TM_from_str "1RB0RB_1RC1RD_0LB0RG_1LE---_1RA0LF_1LE1RF_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5063_09 : ~halts (TM_from_str "1RB0RB_1RC1RD_0LB0RG_1LE---_1RA1LF_0RF0LD_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5063_10 : ~halts (TM_from_str "1RB0RB_1RC1RD_0LB0RG_1LE0LF_1RA0LD_0RB---_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5063_11 : ~halts (TM_from_str "1RB0RB_1RC1RD_0LB0RG_1LE0RF_1RA0LD_0LB---_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5063_12 : ~halts (TM_from_str "1RB0RB_1RC1RD_0LB0RG_1LE1LF_1RA0LD_0RB---_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5063_13 : ~halts (TM_from_str "1RB0RB_1RC1RD_0LB0RG_1LE1RF_1RA0LD_0LB---_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5063_14 : ~halts (TM_from_str "1RB0RB_1RC1RD_0LB0RG_1LE1RF_1RA0LD_1LE---_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
