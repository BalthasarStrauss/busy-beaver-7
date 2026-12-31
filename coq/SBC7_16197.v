(* SBC7_16197.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16197) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16197_00 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD0LD_0LA1LF_1LB0RF_---1RG_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1LD0RD_0RA1RF_1RB0LF_---1LG_0LC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16197_01 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD0LD_0LA1LF_1LB0RG_---1RE_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1LD0RD_0RA1RF_1RB0LG_---1LE_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16197_02 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD0LF_0LA0LG_1LB0LF_0LA---_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1LD0RF_0RA0RG_1RB0RF_0RA---_1LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16197_03 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD0LF_0LA0LG_1LB0RF_0LA0RD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1LD0RF_0RA0RG_1RB0LF_0RA0LD_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16197_04 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD0LF_0LA0LG_1LB0RF_0LA1RB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1LD0RF_0RA0RG_1RB0LF_0RA1LB_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16197_05 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD0LF_0LA0RG_1LB0RG_0LA---_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1LD0RF_0RA0LG_1RB0LG_0RA---_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_16197_06 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD0RG_0LA0LF_1LA---_1RB0LC_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1LD0LG_0RA0RF_1RA---_1LB0RC_0LD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C E [0] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16197_07 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD0RG_0RE1LC_1LF1LA_0LA0LF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1LD0LG_0LE1RC_1RF1RA_0RA0RF_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16197_08 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD1RA_0LA0LG_1LB0LF_0LA---_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1LD1LA_0RA0RG_1RB0RF_0RA---_1LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16197_09 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD1RB_0LA1RD_1LF0LF_0RB1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1LD1LB_0RA1LD_1RF0RF_0LB1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_16197_10 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD1RC_0LA1LF_1RE0LB_0LA0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1LD1LC_0RA1RF_1LE0RB_0RA0LG_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16197_11 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD1RF_0LA---_1LB0RG_0RG0LB_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1LD1LF_0RA---_1RB0LG_0LG0RB_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16197_12 : ~halts (TM_from_str "1RB1LE_0RC1LE_0LD0RA_1LA1LF_0LF0RE_1RC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RE_0RD0LA_1RA1RF_0RF0LE_1LC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16197_13 : ~halts (TM_from_str "1RB1LE_0RC1LE_0LD0RA_1LB1LF_0LF0RE_1RC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RE_0RD0LA_1RB1RF_0RF0LE_1LC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16197_14 : ~halts (TM_from_str "1RB1LE_0RC1LE_0LD1RB_0RE---_1LF0LG_0LA1RC_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RE_0RD1LB_0LE---_1RF0RG_0RA1LC_0LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
