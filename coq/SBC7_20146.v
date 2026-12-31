(* SBC7_20146.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20146) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_20146_00 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1LG0LF_0RF0LB_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20146_01 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1LG0LF_0RF0LB_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20146_02 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1LG0LF_0RF0LB_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_20146_03 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1LG0LF_0RF0LB_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20146_04 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1LG0LF_0RF0LB_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20146_05 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1LG0LF_0RF0LB_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20146_06 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1LG0LF_1RE0LB_0RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20146_07 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1LG0LF_1RE0LB_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_20146_08 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1LG0LF_1RG0LB_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20146_09 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1RB0LF_0RC0LG_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20146_10 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1RB0LF_0RC0LG_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20146_11 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1RB0LF_0RC0LG_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_20146_12 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1RD0LF_0LG0LB_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20146_13 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1RD0LF_1RG0LB_1LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20146_14 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1RF0LF_0RC0LG_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
