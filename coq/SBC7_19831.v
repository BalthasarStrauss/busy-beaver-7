(* SBC7_19831.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19831) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_19831_00 : ~halts (TM_from_str "1RB1LE_1RC1LA_1LD0RF_0RA0LB_0LF0LG_0LD1RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RA_1RD0LF_0LA0RB_0RF0RG_0RD1LB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19831_01 : ~halts (TM_from_str "1RB1LE_1RC1LB_0RD0LA_1LA0LG_1RF0LB_1LC0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RB_0LD0RA_1RA0RG_1LF0RB_1RC0LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B B [0] [1] [0;1] [1] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19831_02 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD1RF_0LA---_1LB1LF_0RG0RC_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19831_03 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RA_1LE0LD_0LF0LG_1RB0LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LA_1RE0RD_0RF0RG_1LB0RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19831_04 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RE_---0LA_1LF1RB_1LG0LF_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LE_---0RA_1RF1LB_1RG0RF_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19831_05 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RE_0LB0LA_1LF0LG_1LD0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LE_0RB0RA_1RF0RG_1RD0RF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19831_06 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RE_0LB0LA_1LF1RB_0RB0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LE_0RB0RA_1RF1LB_0LB0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19831_07 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RE_0LB0LA_1LF1RB_1LD0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LE_0RB0RA_1RF1LB_1RD0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19831_08 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RE_0LB0LA_1LF1RB_1LD0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LE_0RB0RA_1RF1LB_1RD0RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19831_09 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RE_1RC0LA_1LF0LG_1LD0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LE_1LC0RA_1RF0RG_1RD0RF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19831_10 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RG_1LA1RD_1LF0LF_1LC1LE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LG_1RA1LD_1RF0RF_1RC1RE_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19831_11 : ~halts (TM_from_str "1RB1LE_1RC1LD_0RD0RB_1LA0LA_0LG0LF_0RF0LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RD_0LD0LB_1RA0RA_0RG0RF_0LF0RD_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19831_12 : ~halts (TM_from_str "1RB1LE_1RC1LD_0RD1RA_1LE0RE_0LB0LF_0RB0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RD_0LD1LA_1RE0LE_0RB0RF_0LB0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19831_13 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LB0RG_0LA1LE_1RF1RB_---0RB_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19831_14 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LD0RD_0LF0RA_0LD---_1LG0LF_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RD_1RD0LD_0RF0LA_0RD---_1RG0RF_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F E [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.
