(* SBC7_16834.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16834) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16834_00 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE---_1RF0LC_1RF1LG_1RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16834_01 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE0RG_1LF0LC_1RC0RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16834_02 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RG_0LE0RG_1LD1LF_0LA---_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16834_03 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RG_0LE1LB_1LD1LF_0LA---_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16834_04 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RG_0LE1LB_1LD1LF_0LA---_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16834_05 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_0LF0RD_0LG0LB_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16834_06 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1RF1LF_0LA0RG_0LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16834_07 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE0LG_0LF0RD_1RC0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16834_08 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE0LG_1LF1LF_0LA0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16834_09 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE0LG_1RF1LF_0LA0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16834_10 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE0RG_1LG0LF_1RE1LD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16834_11 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE0RG_1RC0LF_0RC1LD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16834_12 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE0RG_1RF0LF_0RC1LD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16834_13 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE0RG_1RF0LF_0RC1LD_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16834_14 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE1RC_0LF0RD_1LG0LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
