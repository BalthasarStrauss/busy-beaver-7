(* SBC7_13924.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13924) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13924_00 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD0RC_1LA0LF_1LD1LB_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD0LC_1RA0RF_1RD1RB_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13924_01 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD0RC_1LA0RC_1LF0RC_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD0LC_1RA0LC_1RF0LC_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_13924_02 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD0RC_1LA0RG_1LF---_0LB0LA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [1] [0] [0;1] [0] [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13924_03 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD1LA_1LD1LE_1LF0LG_1LA0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD1RA_1RD1RE_1RF0RG_1RA0LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13924_04 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD1RB_1LA0LF_1LD0RA_0LA1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD1LB_1RA0RF_1RD0LA_0RA1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13924_05 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD1RB_1LA0LF_1LD0RG_0LA1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD1LB_1RA0RF_1RD0LG_0RA1RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13924_06 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD1RC_0LA1LD_1LF0RA_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD1LC_0RA1RD_1RF0LA_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13924_07 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD1RE_0LA1LD_1LF0RA_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD1LE_0RA1RD_1RF0LA_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13924_08 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD1RF_1LA0LF_1LD0RA_0LA1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD1LF_1RA0RF_1RD0LA_0RA1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13924_09 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD1RG_1LA0LF_1LD0RA_0LA1LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD1LG_1RA0RF_1RD0LA_0RA1RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13924_10 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LA0LC_1LF0RA_1LD1RG_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_0RD---_1RA0RC_1RF0LA_1RD1LG_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D F [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13924_11 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LA0LD_1RA1LF_1LD0RG_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_0RD---_1RA0RD_1LA1RF_1RD0LG_0RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D F [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13924_12 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LA0LG_1LD0RA_1RD0RA_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_0RD---_1RA0RG_1RD0LA_1LD0LA_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13924_13 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD0LA_1LD1RE_1LA1LF_1RB1RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_0LD0RA_1RD1LE_1RA1RF_1LB1LG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13924_14 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD0LA_1LE---_1LA1LG_1RB1LD_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_0LD0RA_1RE---_1RA1RG_1LB1RD_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
