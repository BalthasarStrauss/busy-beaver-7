(* SBC7_15584.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15584) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15584_00 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RE_0LA0LB_0LF1RB_1RB1LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LE_0RA0RB_0RF1LB_1LB1RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15584_01 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RE_0LA1RB_0LA1LF_0RC0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LE_0RA1LB_0RA1RF_0LC0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15584_02 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RF_0RE0LG_---1LF_0LA0LG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LF_0LE0RG_---1RF_0RA0RG_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15584_03 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RF_0RE1RE_---1LF_0LA0LG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LF_0LE1LE_---1RF_0RA0RG_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=101101 d1a=- *)
Lemma sbc7_15584_04 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RF_1LE0LE_0LA1LD_1RG1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LF_1RE0RE_0RA1RD_1LG1LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E D [0] [1] [0;1;0] [1] [1;1;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_15584_05 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RF_1LE0LG_0LA1LD_1LA1RB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LF_1RE0RG_0RA1RD_1RA1LB_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_15584_06 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RF_1LE0LG_0LA1LD_1LA1RB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LF_1RE0RG_0RA1RD_1RA1LB_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_15584_07 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RF_1LE0LG_0LA1LD_1RB1RB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LF_1RE0RG_0RA1RD_1LB1LB_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_15584_08 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RG_0RB0LF_0LA1LE_0LA---_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LG_0LB0RF_0RA1RE_0RA---_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_15584_09 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RG_0RE---_0LA1LF_1LE0LE_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LG_0LE---_0RA1RF_1RE0RE_0LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_15584_10 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RG_0RE---_0LA1LF_1LE0LE_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LG_0LE---_0RA1RF_1RE0RE_1RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_15584_11 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RG_0RE---_0LA1LF_1LE0LE_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LG_0LE---_0RA1RF_1RE0RE_1LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_15584_12 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RG_1LE---_0LA1LF_1LE0LE_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LG_1RE---_0RA1RF_1RE0RE_1RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15584_13 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD1LE_0LA0LG_0RF1LD_---0RD_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD1RE_0RA0RG_0LF1RD_---0LD_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15584_14 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD1LE_0LA0LG_0RF1RD_---0RD_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD1RE_0RA0RG_0LF1LD_---0LD_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
