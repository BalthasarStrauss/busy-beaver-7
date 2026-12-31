(* SBC7_13910.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13910) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13910_00 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1LC_0LA1RF_0RC1LD_---0RG_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13910_01 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1LG_0LA---_1LA1RF_0RG0RA_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13910_02 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1LG_0LA---_1LA1RF_0RG0RA_1RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13910_03 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_0RC1LF_0LA1RG_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13910_04 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_0RC1LF_0LA1RG_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13910_05 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_0RC1LF_0LA1RG_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13910_06 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_0RC1LF_0RA0RG_1RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13910_07 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_0RC1LF_0RA1RG_0LF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13910_08 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_0RC1LF_0RA1RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13910_09 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_0RC1LF_0RA1RG_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13910_10 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_0RC1LF_0RF1RG_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13910_11 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_0RF1LE_0LB1RG_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13910_12 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_0RF1LE_1LD1RG_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13910_13 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_0RF1LE_1LG1RG_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13910_14 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_0RF1LG_0LB0RA_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
