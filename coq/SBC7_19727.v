(* SBC7_19727.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19727) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19727_00 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA0RE_0LA0RG_0RC---_0LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19727_01 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA0RE_0RB0RG_0LC---_0LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19727_02 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA0RE_0RB0RG_0LC---_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_19727_03 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA1LC_0LC0RF_0RG0LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C G [0] [0] [1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;0;1;0;1;0] [1] [0;0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19727_04 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA1RE_0LA0RG_0LA---_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19727_05 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA1RE_0LA0RG_0LA---_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19727_06 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA1RE_0LA0RG_0LA---_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19727_07 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA1RE_0LA0RG_0LA---_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19727_08 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA1RE_0LA0RG_0LG---_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19727_09 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA1RE_0LA0RG_0RC---_0LB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19727_10 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA1RE_0LA0RG_0RC---_0LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19727_11 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA1RE_0LA0RG_0RC---_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19727_12 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA1RE_0LA0RG_0RC---_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19727_13 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA1RE_0LA0RG_0RC---_1LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19727_14 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA1RE_0LA0RG_0RC---_1RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
