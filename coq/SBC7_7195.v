(* SBC7_7195.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7195) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7195_00 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD1LF_1LE---_1RF1RG_1RA0LC_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7195_01 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD1RA_1RE---_1LF0RA_1LB1LG_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7195_02 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD---_0LE0LE_1LA0LF_0RE1LD_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7195_03 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD---_0LE0LE_1LA0LF_0RF1LD_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7195_04 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD---_1LE0RC_1LA0LF_1LE0LE_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7195_05 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LD_0RE1LF_1LB---_1LA0LD_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7195_06 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LD_0RE1LF_1LB---_1RA0LD_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7195_07 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LD_1LE0RF_1LA0LD_0LD---_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7195_08 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LD_1LE0RF_1RA0LD_0LD---_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7195_09 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LD_1RE1LF_0LD---_1LA0LD_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7195_10 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LD_1RE1LF_0LD---_1RA0LD_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7195_11 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LE_0LC---_0LF1LF_1RA0LE_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7195_12 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LE_0LC---_0RB1LF_1LA0LE_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7195_13 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LE_0LC---_0RB1LF_1RA0LE_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7195_14 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LE_0LC---_0RE1LF_1LA0LE_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
