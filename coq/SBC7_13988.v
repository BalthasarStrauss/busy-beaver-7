(* SBC7_13988.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13988) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13988_00 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1RF_0RC1LD_0RG0LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13988_01 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1RF_0RC1LD_0RG0RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13988_02 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1RF_0RC1LD_1RG0RF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13988_03 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1RF_0RC1LD_1RG0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_13988_04 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0RE0RG_0RC1LF_0LA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_13988_05 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0RE0RG_0RC1LF_0LA1RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1001 d1=1101 d1a=- *)
Lemma sbc7_13988_06 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RB_0LA0LD_1LF0RG_1LC0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LE_1RD1LB_0RA0RD_1RF0LG_1RC0RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B E [1] [0] [0;1] [0] [1;0;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_13988_07 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RE_0LA---_0RF0LG_1LD1RA_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13988_08 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RF_0LA---_0RC0LB_1RG0RD_0LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13988_09 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RF_0LA---_0RC0LB_1RG0RD_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13988_10 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RF_0LA---_0RC0LB_1RG0RD_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13988_11 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RF_0LA---_0RC0LB_1RG0RD_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13988_12 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RF_0LA---_0RC0LB_1RG0RD_1LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13988_13 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RF_0LA---_0RC0LB_1RG0RD_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13988_14 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RF_0LA---_0RC0LB_1RG1RD_0LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
