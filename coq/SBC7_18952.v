(* SBC7_18952.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18952) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18952_00 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RA_0LE---_0LF0LF_1RG0LB_1LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18952_01 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RA_0LE---_1LG0LF_0LB0LB_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18952_02 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RA_0LE---_1LG0LF_0LB0LB_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18952_03 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RA_0LE---_1LG0LF_0RE0LB_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18952_04 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RA_0LE---_1LG0LF_0RF0LB_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18952_05 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RA_0LE---_1LG0LF_1LD0LB_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18952_06 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RA_0LE---_1LG0LF_1RE0LB_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18952_07 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RA_0LE---_1LG0LF_1RF0LB_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18952_08 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RA_0LE---_1RD0LF_0LG0LB_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18952_09 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RA_0LE---_1RD0LF_1RG0LB_1LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18952_10 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RA_0LE0RG_1RC0LF_0RC1LD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18952_11 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RA_0LE0RG_1RF0LF_0RC1LD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18952_12 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RA_0LE0RG_1RF0LF_0RC1LD_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18952_13 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RA_0LE1RC_0LF0LF_1LG0LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18952_14 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RA_0LE1RC_1RD0LF_1LG0LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
