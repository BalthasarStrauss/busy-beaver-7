(* SBC7_13899.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13899) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13899_00 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RF_0LA---_0RC1RD_1RB0LE_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13899_01 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RF_0LA---_0RC1RD_1RB0RD_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13899_02 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RF_0LA---_0RC1RD_1RB1RE_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13899_03 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RF_0LA0LB_1RC0RA_0RC1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD1LF_0RA0RB_1LC0LA_0LC1LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13899_04 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RF_0LA0RB_0RC1RC_0RD1RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13899_05 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RF_0LA0RB_0RC1RC_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13899_06 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RF_0LA0RB_0RC1RD_0RD1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13899_07 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RF_0LA0RG_0RC0LB_0RD0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13899_08 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RF_0LA0RG_0RC0LE_0RD0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13899_09 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RF_0LA0RG_0RC1RD_0RD0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13899_10 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RF_0RE---_0LF1LB_1LG0RA_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD1LF_0LE---_0RF1RB_1RG0LA_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13899_11 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RG_0RE---_0LF1RF_1LG0RA_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD1LG_0LE---_0RF1LF_1RG0LA_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13899_12 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD---_1LA1RF_1LD1RB_0LA1LG_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD---_1RA1LF_1RD1LB_0RA1RG_0LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D F E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13899_13 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD0LA_1LA0RC_0LF1RG_---1RC_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD0RA_1RA0LC_0RF1LG_---1LC_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13899_14 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD0RA_1LA0LB_1LF0RA_0LA0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD0LA_1RA0RB_1RF0LA_0RA0RF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
