(* SBC7_16745.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16745) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16745_00 : ~halts (TM_from_str "1RB1RC_0RC1LG_1LD0LF_0LA0RE_0RC0LC_0RG---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16745_01 : ~halts (TM_from_str "1RB1RC_0RC1LG_1LD0LF_0LA0RE_1RA0LC_0RE---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16745_02 : ~halts (TM_from_str "1RB1RC_0RC1LG_1LD0LF_0LA0RE_1RA0LC_0RE---_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16745_03 : ~halts (TM_from_str "1RB1RC_0RC1LG_1LD0LF_0LA0RE_1RA0LC_0RE0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16745_04 : ~halts (TM_from_str "1RB1RC_0RC1LG_1LD1RA_0LA1RE_0RF0LE_0LB0RB_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16745_05 : ~halts (TM_from_str "1RB1RC_0RC1LG_1LD1RA_0LA1RE_0RF0LE_1LD0RB_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16745_06 : ~halts (TM_from_str "1RB1RC_0RC1LG_1LD1RF_0LA0RE_---0LC_1RB0RD_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16745_07 : ~halts (TM_from_str "1RB1RC_0RC1RA_0LD1RF_1RE0LD_1LE0LA_0RG---_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16745_08 : ~halts (TM_from_str "1RB1RC_0RC1RA_0LD1RG_1RE0LD_1LF0RB_0LB0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16745_09 : ~halts (TM_from_str "1RB1RC_0RC1RA_0LD1RG_1RE0LD_1LF0RB_1RB0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0100 d1=0111 d1a=0111 *)
Lemma sbc7_16745_10 : ~halts (TM_from_str "1RB1RC_0RC1RA_0RD0LF_1LE0RG_1LA1LG_---1LE_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E G C [1] [0] [0;1] [0] [0;1;0;0] [0;1;1;1] [0;1;0;1] [0;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16745_11 : ~halts (TM_from_str "1RB1RC_0RC1RA_1LD1RE_0LA0RE_0RG0LF_1LD---_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16745_12 : ~halts (TM_from_str "1RB1RC_0RC1RA_1LD1RF_0LA0RE_0RC0LC_0RG---_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16745_13 : ~halts (TM_from_str "1RB1RC_0RC1RA_1LD1RF_0LA0RE_1RB0LC_0RG---_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16745_14 : ~halts (TM_from_str "1RB1RC_0RC1RA_1LD1RF_0LA1RE_0RC0LE_0RG---_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
