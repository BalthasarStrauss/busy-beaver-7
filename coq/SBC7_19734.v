(* SBC7_19734.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19734) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19734_00 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RD_0LA1RB_0LF1LG_0RC0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LD_0RA1LB_0RF1RG_0LC0RD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19734_01 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RD_0LA1RF_0RB1LF_0RC0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LD_0RA1LF_0LB1RF_0LC0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19734_02 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RE_0LA0RF_1LC1RB_0LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LE_0RA0LF_1RC1LB_0RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19734_03 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RE_0LA0RF_1LC1RB_0LG0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LE_0RA0LF_1RC1LB_0RG0RF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19734_04 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RE_0LA0RF_1LF1RB_0RB0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LE_0RA0LF_1RF1LB_0LB0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19734_05 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RE_0LA1RE_1LC0LF_0RA0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LE_0RA1LE_1RC0RF_0LA0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19734_06 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RE_0LA1RE_1LF0LG_1LD---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LE_0RA1LE_1RF0RG_1RD---_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19734_07 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RE_0LA1RE_1LF0LG_1LD---_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LE_0RA1LE_1RF0RG_1RD---_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19734_08 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RE_0LA1RF_1LC0LF_0RA0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LE_0RA1LF_1RC0RF_0LA0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19734_09 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RE_0LA1RF_1LC1RB_0LB0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LE_0RA1LF_1RC1LB_0RB0RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19734_10 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RE_0LA1RF_1LC1RB_0LG0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LE_0RA1LF_1RC1LB_0RG0RF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19734_11 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RE_0LA1RG_1LC0LF_0RA---_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LE_0RA1LG_1RC0RF_0LA---_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19734_12 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RE_0LA1RG_1LC0LF_0RA---_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LE_0RA1LG_1RC0RF_0LA---_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19734_13 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RE_0LA1RG_1LF1RB_0RB---_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LE_0RA1LG_1RF1LB_0LB---_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19734_14 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD0RE_0LA1RG_1LF1RB_1LD---_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD0LE_0RA1LG_1RF1LB_1RD---_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
