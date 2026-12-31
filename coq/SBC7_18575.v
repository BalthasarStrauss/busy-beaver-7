(* SBC7_18575.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18575) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18575_00 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0RB_1LD0LE_1RA0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;1;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18575_01 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0RB_1LD0LE_1RA0LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18575_02 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0RB_1LD0LE_1RA0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;1;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18575_03 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0RB_1LD0LE_1RA0LE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18575_04 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0RB_1LD0LE_1RA1RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;1;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18575_05 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0RB_1LD0LE_1RA1RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18575_06 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0RB_1LD0LE_1RG0LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18575_07 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0RB_1LD0LE_1RG0LE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18575_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA0RB_1LD0LE_1RG1RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18575_09 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA---_0LF0LB_0RB0RD_0LG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18575_10 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA---_0LF0LG_0RB0RD_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18575_11 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA---_0LF0LG_0RB1RB_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18575_12 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA---_0LF0LG_0RB1RG_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_18575_13 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA---_0LF0LG_0RG0RD_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_18575_14 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA---_0LF0LG_0RG1RB_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.
