(* SBC7_12878.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12878) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12878_00 : ~halts (TM_from_str "1RB0LB_0RC0RE_1RD---_0LB0RG_1LF0RD_0LG1LB_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12878_01 : ~halts (TM_from_str "1RB0LB_0RC0RE_1RD1LF_0LB1RE_1LB0RF_0LG0RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_12878_02 : ~halts (TM_from_str "1RB0LB_0RC0RF_0LD1LG_0LE1RA_1LA1LE_1RB0RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LF_0RD1RG_0RE1LA_1RA1RE_1LB0LG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12878_03 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RA_0RD1LE_0LA1RG_0LC---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12878_04 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RA_0RE0RF_0LA1LE_0LC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12878_05 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RA_0RE0RG_0LA1LE_0LC---_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12878_06 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA0RB_1LC0RD_0LG---_1LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12878_07 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA0RG_0LF0RD_0LC1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12878_08 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA1RE_1LE1RB_0LC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12878_09 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD0RG_1LE1RB_0LA1LF_1LA---_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD0LG_1RE1LB_0RA1RF_1RA---_1LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12878_10 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD0LE_0LA0LG_0RF---_1RA0RB_0LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12878_11 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1LE_0LA0RE_0RF0RE_1RA0LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12878_12 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RA_0LE0RF_1RB1RF_0LA0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12878_13 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RA_0RE0RF_---1LF_0LA0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12878_14 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RA_0RE0RF_0RB1LF_0LA0LD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
