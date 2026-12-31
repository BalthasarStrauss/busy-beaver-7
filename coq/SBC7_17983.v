(* SBC7_17983.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17983) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17983_00 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RG_0LA0LF_1LF1LB_1LD---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LG_0RA0RF_1RF1RB_1RD---_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D F [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17983_01 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LC1RD_0RG0LA_1RF1RE_1LD---_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17983_02 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD1RE_0LA0RG_1RF1LD_0RD---_1RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17983_03 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD0RD_0LA1RB_0RF0RA_1LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD0LD_0RA1LB_0LF0LA_1RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17983_04 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD0RD_0LA1RB_0RF1RF_1LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD0LD_0RA1LB_0LF1LF_1RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17983_05 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD0RA_1LA0LF_1LD1LG_0LA1RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD0LA_1RA0RF_1RD1RG_0RA1LB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_17983_06 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD0RA_1LE0LA_0LF1LB_1RC0RB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD0LA_1RE0RA_0RF1RB_1LC0LB_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17983_07 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD0RA_1LA0LF_1LD1LB_0LA1RB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD0LA_1RA0RF_1RD1RB_0RA1LB_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17983_08 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD1RG_1LA0RG_1LF1RG_0LA0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD1LG_1RA0LG_1RF1LG_0RA0RF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17983_09 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD1RA_0LA0RE_0RF0LG_1LD---_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17983_10 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD1RB_1LA1RF_0LF1LB_0RG0LD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17983_11 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0RG_1LE---_1LF1LB_0LA1LF_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0LG_1RE---_1RF1RB_0RA1RF_0LF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_17983_12 : ~halts (TM_from_str "1RB0LE_0RC0RE_0LD---_0LD1RE_1LF1RG_1LA0LF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_0RD---_0RD1LE_1RF1LG_1RA0RF_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=111 *)
Lemma sbc7_17983_13 : ~halts (TM_from_str "1RB0LE_0RC0RE_0RD0LA_1LD1LA_1LF0RC_1LA0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_0LD0RA_1RD1RA_1RF0LC_1RA0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_17983_14 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LC1RD_---0RA_1LF1RG_1LA0LF_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RC1LD_---0LA_1RF1LG_1RA0RF_0RD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
