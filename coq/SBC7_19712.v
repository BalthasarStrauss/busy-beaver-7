(* SBC7_19712.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19712) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19712_00 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LF_0LA1RB_1LD1LB_0RF0RD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RF_0RA1LB_1RD1RB_0LF0LD_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19712_01 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RA_0LA0LC_0RF0RD_0RB0LB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19712_02 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RA_0LA0LC_0RF0RD_0RB1LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_19712_03 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RA_0LA0LF_0LF1RD_0RB1LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19712_04 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RA_0LA0LF_0RF1RD_0RB1LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_19712_05 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RA_0LA0LF_1RF1RD_0RB1LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19712_06 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RB_0RE0RD_0LB1LF_0LA---_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LB_0LE0LD_0RB1RF_0RA---_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19712_07 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RB_0RE1LG_0LB1LF_0RD---_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LB_0LE1RG_0RB1RF_0LD---_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19712_08 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RC_1LA0RF_0LA0LF_1LB0LA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LC_1RA0LF_0RA0RF_1RB0RA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19712_09 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RC_1LA0RF_0LA0LF_1LB0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LC_1RA0LF_0RA0RF_1RB0RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19712_10 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RC_1LA0RF_0LA0LF_1LB0LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LC_1RA0LF_0RA0RF_1RB0RA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19712_11 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RD_1LA0LF_1LF1LB_0LA0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LD_1RA0RF_1RF1RB_0RA0LA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_19712_12 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RE_0LA---_1LF0LC_0LB1LA_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LE_0RA---_1RF0RC_0RB1RA_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_19712_13 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RE_0LA---_1LF0LC_0LB1RB_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LE_0RA---_1RF0RC_0RB1LB_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_19712_14 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RE_0LA---_1LF1LF_0LB1LA_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1LE_0RA---_1RF1RF_0RB1RA_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.
