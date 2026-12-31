(* SBC7_19728.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19728) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19728_00 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA1RE_0LA0RG_0RC---_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19728_01 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA1RE_1LA0RG_---1RC_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19728_02 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0RA0LA_0LA1RD_0LF0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19728_03 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_0LA0LD_1LD0LF_0LG0RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_0RA0RD_1RD0RF_0RG0LD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19728_04 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_0LA0LD_1LD0LF_0LG0RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_0RA0RD_1RD0RF_0RG0LF_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19728_05 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_0LA0LD_1LD0LF_1LG1LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_0RA0RD_1RD0RF_1RG1RB_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19728_06 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RD_0LA1LG_1LF0RB_0LA0LD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LD_0RA1RG_1RF0LB_0RA0RD_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19728_07 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RE_0LE1LG_1RB0LB_0LC0RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19728_08 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RF_0LA0LG_1LD0RB_0LA1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LF_0RA0RG_1RD0LB_0RA1LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19728_09 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RG_0LA0RB_0RB0RG_0LC---_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19728_10 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RG_0LA0RB_1RB0RG_0LC---_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_19728_11 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD0LD_1LC1LA_1LA0LB_1RB1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_19728_12 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD0LD_1LC1LA_1LA1LE_1RB1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_19728_13 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD0LD_1LC1LA_1LA1RD_1RB1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_19728_14 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD0LD_1LC1LE_1LA1LE_1RB1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.
