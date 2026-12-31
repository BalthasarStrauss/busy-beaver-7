(* SBC7_13902.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13902) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13902_00 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0RF_0LA1LG_0RF1LC_1LC1RA_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13902_01 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RA_0LA---_0RC0LF_0LG0RD_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13902_02 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RA_0LA---_0RC0LF_0LG0RD_0LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13902_03 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RA_0LA---_0RC0LF_0LG0RD_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13902_04 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RA_0LA---_0RC0LF_0LG0RD_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13902_05 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RA_0LA---_0RC0LF_0LG0RD_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13902_06 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RA_0LA---_0RC0LF_0LG0RD_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13902_07 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RA_0LA---_0RC0LF_0LG0RF_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13902_08 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RA_0LA---_0RC0LF_0LG1RB_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13902_09 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RA_0LA---_0RC0LF_0LG1RB_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13902_10 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RA_0LA---_0RC0LF_0LG1RB_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13902_11 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RA_0LA---_0RC0LF_0LG1RE_0LC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13902_12 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RA_0LA---_0RC0LF_0LG1RE_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13902_13 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RA_0LA---_0RC0LF_0LG1RE_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13902_14 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RA_0LA---_0RC0LF_0LG1RE_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
