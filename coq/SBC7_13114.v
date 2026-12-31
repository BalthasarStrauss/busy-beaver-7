(* SBC7_13114.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13114) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13114_00 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA---_1LC0RF_0RG0RF_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13114_01 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA1RA_0RF---_1RG0RB_0RD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13114_02 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA1RE_1LD0RF_1RA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13114_03 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RF_1LE0LA_0RD1RD_0RG---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13114_04 : ~halts (TM_from_str "1RB0LB_0RC0LD_1RD1RF_1LE---_0LA1LB_0RG1LF_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13114_05 : ~halts (TM_from_str "1RB0LB_0RC0LD_1RD1RF_1LE---_0LA1RF_0RG1LF_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13114_06 : ~halts (TM_from_str "1RB0LB_0RC0LE_0RD1LC_1LA1RF_0LA1LE_0RG---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13114_07 : ~halts (TM_from_str "1RB0LB_0RC0LE_0RD1RF_1LA0RC_0LA1LE_0RG---_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13114_08 : ~halts (TM_from_str "1RB0LB_0RC0LE_1LD1RE_0LA1LA_0RF0LG_1RC0RB_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13114_09 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD---_1LB0RF_0LA0LG_1RG0RC_0RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13114_10 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD---_1LB0RF_0LA1RB_1RG0RB_1RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13114_11 : ~halts (TM_from_str "1RB0LB_0RC0LF_0RD---_1LE0RE_0LF0LA_1LG0LB_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RF_0LD---_1RE0LE_0RF0RA_1RG0RB_0LE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13114_12 : ~halts (TM_from_str "1RB0LB_0RC0LF_0RD1RE_0LE---_1LF0RG_0LA1LB_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13114_13 : ~halts (TM_from_str "1RB0LB_0RC0LF_0RD1RE_0LE1LF_1LC0RG_0LA---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13114_14 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RA_0RD1LE_0LA---_0RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
