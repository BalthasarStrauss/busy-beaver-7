(* SBC7_18562.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18562) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18562_00 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC0LB_0LF0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_18562_01 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC0LB_0RG---_0LD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18562_02 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC0LB_0RG---_0LD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18562_03 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC0LB_0RG---_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18562_04 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC0LE_0LF0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18562_05 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC0LE_0LF0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18562_06 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC0LF_0RC0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18562_07 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC0LF_0RC1LG_0RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18562_08 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC0LF_0RC1RG_0LG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18562_09 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC0LF_0RC1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18562_10 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC0LF_0RG0RD_1LD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18562_11 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC0LF_0RG0RD_1LD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18562_12 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC0LF_0RG0RD_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18562_13 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC0LG_0RC---_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18562_14 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC0LG_0RC---_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
