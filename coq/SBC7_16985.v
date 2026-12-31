(* SBC7_16985.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16985) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16985_00 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RF_0LA---_0LF---_0RG0LB_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16985_01 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RF_0LA---_0LF0RG_1LA0LB_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16985_02 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RF_0LA---_0LF1RB_0LE1LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD1LF_0RA---_0RF1LB_0RE1RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16985_03 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RF_0LA0LB_0LD---_0RG---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16985_04 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RF_0LA0LB_1LA0LD_0RG---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16985_05 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RF_0LA0LB_1LC---_0RG0LD_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16985_06 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RF_0LA0LB_1LF---_0RG1RB_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16985_07 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RG_0LA---_0LE1LF_0LB0RC_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD1LG_0RA---_0RE1RF_0RB0LC_0LC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16985_08 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RG_0LA---_0LE1LF_0LB0RC_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD1LG_0RA---_0RE1RF_0RB0LC_0LC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16985_09 : ~halts (TM_from_str "1RB1RE_0RC0LD_1RD0LB_0LA0LE_0RF0LG_1LF1RC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16985_10 : ~halts (TM_from_str "1RB1RE_0RC0LD_1RD0RB_0LE1RG_1LA1RF_1LB---_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16985_11 : ~halts (TM_from_str "1RB1RE_0RC0LD_1RD0RB_0LE1RG_1LA1RF_1LB---_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16985_12 : ~halts (TM_from_str "1RB1RE_0RC0LD_1RD1RG_1LE0RB_0RC0LF_0LD1LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16985_13 : ~halts (TM_from_str "1RB1RE_0RC0LE_0LC1RD_0RE---_1LF1RG_0LA0RB_0RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16985_14 : ~halts (TM_from_str "1RB1RE_0RC0LE_0LD---_0LE0LF_1RF1LD_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
