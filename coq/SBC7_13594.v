(* SBC7_13594.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13594) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13594_00 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1LE1LC_1RF0LF_1RC1RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13594_01 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1LF0LE_1RA1LD_1RA0LB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13594_02 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1LF0LE_1RA1LD_1RA1RC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13594_03 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1RD1RE_0RG1LF_0RA0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13594_04 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1RD1RE_0RG1LF_0RB0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13594_05 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1RD1RE_1RB1LF_0RA0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13594_06 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1RD1RE_1RB1LF_0RB0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13594_07 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1RE1LC_0RG0RF_0LD---_0LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13594_08 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1RG0LE_---0LF_0RD1RC_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13594_09 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1RG0LE_---0LF_1LD1RF_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13594_10 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1RG0LE_---1LF_0RB0LE_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13594_11 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1RG1RE_---1LF_0RA0LE_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13594_12 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1RG1RE_---1LF_0RB0LE_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13594_13 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RE_1LB1LD_0RF0LE_1RG---_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13594_14 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RE_1LB1LD_0RF1LE_---1RG_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
