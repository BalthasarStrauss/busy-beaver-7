(* SBC7_13987.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13987) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13987_00 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA0RG_0RC1LF_0LA1RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13987_01 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA0RG_0RC1LF_0LA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13987_02 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA0RG_0RC1LF_0LA1RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13987_03 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA0RG_0RC1LF_0RA1RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13987_04 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA0RG_0RC1LF_0RF1RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13987_05 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1LF_0RC1LD_1RE1RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13987_06 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1RD_0RC1LF_0RD1RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13987_07 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1RF_0RC1LD_---0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13987_08 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1RF_0RC1LD_---0RG_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13987_09 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1RF_0RC1LD_---0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13987_10 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1RF_0RC1LD_0LA0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13987_11 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1RF_0RC1LD_0LB0RG_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13987_12 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1RF_0RC1LD_0RA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_13987_13 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1RF_0RC1LD_0RA0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13987_14 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1RF_0RC1LD_0RC0RG_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
