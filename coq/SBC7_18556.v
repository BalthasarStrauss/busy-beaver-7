(* SBC7_18556.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18556) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18556_00 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RF_0RC0RF_0LC0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18556_01 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RF_0RC0RF_0LG0RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18556_02 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RF_0RF0RG_0RG0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18556_03 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RG_0RC0LF_0RC1RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18556_04 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RG_0RC0RF_0LC---_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18556_05 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RG_0RC0RF_0LC---_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18556_06 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RG_0RC1RF_0LF1LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18556_07 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RG_0RF0RG_1LD---_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_18556_08 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RG_1LF0LB_1RC1RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_18556_09 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RG_1LF0LB_1RC1RF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_18556_10 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RG_1LF0LB_1RD1RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18556_11 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RE_0LA0RA_0RF0LG_1LA---_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18556_12 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RE_0LA0RA_0RF0LG_1LA---_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18556_13 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RF_0LA---_0RC0LB_1RG0LA_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18556_14 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RF_0LA---_0RC0LB_1RG0LE_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
