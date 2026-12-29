(* SBC7_718.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 718) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_718_00 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LB_1LC0RB_1RC0RG_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_718_01 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LB_1LC0RE_1RC0RG_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_718_02 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LB_1LC0RE_1RC0RG_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_718_03 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LB_1LC0RG_1RC0RG_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_718_04 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LB_1LC0RG_1RC0RG_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_718_05 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LE_1LC0RB_1RC0RG_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_718_06 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LE_1LC0RB_1RC0RG_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_718_07 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LE_1LC0RE_1RC0RG_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_718_08 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LE_1LC0RE_1RC0RG_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_718_09 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LE_1LC0RG_1RC0RG_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_718_10 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LE_1LC0RG_1RC0RG_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_718_11 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LG_1LA0RB_1RC0RG_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_718_12 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LG_1LA0RB_1RC0RG_1LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_718_13 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LG_1LA0RE_1RC0RG_1LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_718_14 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_0LE1LG_1LA0RG_1RC0RG_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.
