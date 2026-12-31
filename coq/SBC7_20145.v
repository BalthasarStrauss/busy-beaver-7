(* SBC7_20145.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20145) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20145_00 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_1RE---_0LF1LF_1RC0LG_1LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20145_01 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1LG_0LE---_1LF0LC_1RG0LE_0RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20145_02 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_0LF0LF_1RG0LB_1LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20145_03 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1LF0LF_0RC0RG_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20145_04 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1LF0LF_0RC0RG_0LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_20145_05 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1LG0LF_0RC0LG_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20145_06 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1LG0LF_0RE0LB_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20145_07 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1LG0LF_0RE0LB_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20145_08 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1LG0LF_0RE0LB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20145_09 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1LG0LF_0RE0LB_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20145_10 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1LG0LF_0RE0LB_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20145_11 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1LG0LF_0RE0LB_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20145_12 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1LG0LF_0RE0LB_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20145_13 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1LG0LF_0RE0LB_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_20145_14 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE---_1LG0LF_0RF0LB_0LA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.
