(* SBC7_16154.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16154) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16154_00 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0RG_0LA0RB_1LF---_0LC0LD_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD0LG_0RA0LB_1RF---_0RC0RD_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G E D [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_16154_01 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0RG_1RA---_0LA0LF_1LE0LC_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_16154_02 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RA_0LA---_1LF0LF_0RG1LD_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16154_03 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RA_0LA---_1LF0LF_0RG1LD_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16154_04 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA---_0LF0LF_1LG0LD_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA---_0RF0RF_1RG0RD_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16154_05 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA---_0LF0RA_1LG0LD_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA---_0RF0LA_1RG0RD_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16154_06 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA---_0LF0RB_1LG0LD_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA---_0RF0LB_1RG0RD_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16154_07 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA---_0LF1LG_1LA0LD_0RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA---_0RF1RG_1RA0RD_0LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16154_08 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA---_0LF1LG_1LA0LD_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA---_0RF1RG_1RA0RD_0LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16154_09 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RF_0LA---_0LA1RG_0RE0RD_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16154_10 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RF_0LA---_0LA1RG_0RE1RD_0LB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16154_11 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RF_0LA1RG_0LA1LB_0RD0LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16154_12 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RF_0LA1RG_0LA1RF_0RD0LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16154_13 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD---_1LA0LG_1LF0RD_0RE0LB_0LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B E [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16154_14 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD---_1LE0RG_0RF0LE_0LG0LB_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
