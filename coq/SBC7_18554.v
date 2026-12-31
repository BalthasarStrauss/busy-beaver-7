(* SBC7_18554.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18554) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18554_00 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD---_0RA0RG_1LF0RA_1LA0LE_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18554_01 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD0LG_0LA0RD_0RF1LC_1LC1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18554_02 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD0LG_0LA0RD_0RF1LC_1LG1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18554_03 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD0RD_0LA1RF_1LD0LE_1RB0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [0;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18554_04 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1LE_0LA1RG_0RF1LD_0LB1RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_18554_05 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_0LF0LB_0RB1RG_1RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=1111 *)
Lemma sbc7_18554_06 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_0LF0LB_1RE1RG_1RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=1111 *)
Lemma sbc7_18554_07 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_0LF0LB_1RG0RE_1RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_18554_08 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_0LF0LB_1RG1RF_1LG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=1111 *)
Lemma sbc7_18554_09 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_0LF0LB_1RG1RF_1RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=1111 *)
Lemma sbc7_18554_10 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_0LF0LB_1RG1RG_1RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18554_11 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_0RC0LF_0RC1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18554_12 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_0RC0LF_0RC1RG_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_18554_13 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_1LF0LB_1RC1RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_18554_14 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA---_1LF0LB_1RC1RG_1LF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.
