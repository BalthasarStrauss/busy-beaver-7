(* SBC7_12932.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12932) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12932_00 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RF_0RD1RF_0LG---_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12932_01 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RF_0RD1RF_0LG---_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12932_02 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1LF_0RD1RD_0RF0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12932_03 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1LF_0RD1RD_0RG---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12932_04 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1RF_0RD0LB_0LF0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_12932_05 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1RF_0RD1RB_0RG---_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E F [0] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12932_06 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1RF_0RD1RD_0LF0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12932_07 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LE1RG_0RG1RF_0LD---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12932_08 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RF_0LE0RG_1RB0LB_0RD0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12932_09 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RG_0RE0RB_0LF1LF_0LA---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12932_10 : ~halts (TM_from_str "1RB0LB_0RC0LB_1RD---_1LD0RE_0RF1LF_0LG0RC_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12932_11 : ~halts (TM_from_str "1RB0LB_0RC0LB_1RD---_1LE0RE_0RF0LE_0LG0RC_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12932_12 : ~halts (TM_from_str "1RB0LB_0RC0LB_1RD---_1LE0RF_0LA0LE_0RG0LF_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12932_13 : ~halts (TM_from_str "1RB0LB_0RC0LB_1RD0LD_1LE1RB_---0LF_0LA1RG_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12932_14 : ~halts (TM_from_str "1RB0LB_0RC0LB_1RD0LF_1LE0RE_0LA0LE_1LG0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
