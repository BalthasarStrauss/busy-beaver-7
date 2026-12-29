(* SBC7_3054.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3054) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_3054_00 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_1LA1LE_0LC1LF_0RG---_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_3054_01 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_1LA1LE_0LC1RA_0RG---_1LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_3054_02 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_1LA1LE_0LC1RA_0RG---_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3054_03 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_1LA1LE_0RA1RC_1RG---_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3054_04 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_1LA1LE_0RA1RC_1RG---_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_3054_05 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_1LB1LE_0LC0LF_0RG---_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_3054_06 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_1LB1LE_0LC0LF_0RG---_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_3054_07 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_1LB1LE_0LC0LF_0RG---_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_3054_08 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_1LB1LE_0LC1LF_0RG---_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_3054_09 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_1LB1LE_0LC1LF_0RG---_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_3054_10 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_1LB1LE_0LC1LF_0RG---_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_3054_11 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_1LB1LE_0LC1RA_0RG---_1LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;0;1;1] [1;0;1;0] [0;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_3054_12 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_1LB1LE_0LC1RA_0RG---_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_3054_13 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_1LB1LE_0LC1RA_0RG---_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_3054_14 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_1LB1LE_0LC1RA_0RG---_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.
