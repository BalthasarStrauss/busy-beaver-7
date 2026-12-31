(* SBC7_19757.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19757) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19757_00 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RA_0LA1RE_0LA0RG_0LD---_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19757_01 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RA_0LA1RE_0LA0RG_0RC---_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19757_02 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RA_0LA1RE_0LA0RG_0RC---_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19757_03 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RA_0LA1RE_0LA0RG_0RC---_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19757_04 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RA_0LA1RE_0LA0RG_0RC---_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19757_05 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RB_0LA0RB_0LF---_1LG0LD_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1LB_0RA0LB_0RF---_1RG0RD_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19757_06 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD0LA_1LA0RC_1LF1LG_0LD0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD0RA_1RA0LC_1RF1RG_0RD0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19757_07 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD0LE_0LA1RB_0RB0LG_1LE---_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19757_08 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD0RC_0LA1RB_0RB0LG_1LE---_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19757_09 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1LC_1LA0RC_1LF1LG_0LD0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD1RC_1RA0LC_1RF1RG_0RD0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_19757_10 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1RF_0LA---_1LB0RB_0RG0LF_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F A [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_19757_11 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1RF_0LA---_1LB0RC_0RG0LF_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F A [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19757_12 : ~halts (TM_from_str "1RB1LE_0RC1RG_0LD---_1LA0RG_0RF1LE_0RA0LD_1RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=001100 d1a=- *)
Lemma sbc7_19757_13 : ~halts (TM_from_str "1RB1LE_0RC1RG_0LD1RB_1LE0RB_1LF1LC_0LA---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [0;0;1;1;0;0] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19757_14 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD---_0RA0LF_0RD1LE_1LA0RG_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
