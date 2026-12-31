(* SBC7_19657.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19657) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19657_00 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LG_0LF0RC_0RC0LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RG_0RF0LC_0LC0RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19657_01 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1RB_0LF0RD_0RG1LF_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LB_0RF0LD_0LG1RF_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19657_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1RB_0LF1LF_0RC1LG_0RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LB_0RF1RF_0LC1RG_0LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19657_03 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1RB_1LF0LB_0LA1RG_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LB_1RF0RB_0RA1LG_0RG0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19657_04 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1RB_1LF1LD_0LA1RG_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LB_1RF1RD_0RA1LG_0RG0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19657_05 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1RF_0LF0LG_0RC0LD_0RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LF_0RF0RG_0LC0RD_0LG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19657_06 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1RF_0LF1LB_0RC0LG_1RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LF_0RF1RB_0LC0RG_1LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19657_07 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1RF_0LF1LB_0RC1RG_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LF_0RF1RB_0LC1LG_0RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19657_08 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RE_0LA0RD_1LF0RD_0LG---_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LE_0RA0LD_1RF0LD_0RG---_0LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19657_09 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RE_0LA1RB_1LF0RD_0LG---_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LE_0RA1LB_1RF0LD_0RG---_0LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19657_10 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RE_0LA1RB_1LF0RD_0LG---_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LE_0RA1LB_1RF0LD_0RG---_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19657_11 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RE_0LA1RG_1LC0RF_0LA0RD_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LE_0RA1LG_1RC0LF_0RA0LD_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19657_12 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RE_0LA1RG_1LC0RF_0LA0RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LE_0RA1LG_1RC0LF_0RA0LF_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19657_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RE_0LA1RG_1LC1RF_0RC1LC_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LE_0RA1LG_1RC1LF_0LC1RC_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19657_14 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RE_1RC1RA_1RF0LG_1RC0RB_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
