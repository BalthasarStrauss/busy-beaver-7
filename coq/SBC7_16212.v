(* SBC7_16212.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16212) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16212_00 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LD_0LA0RG_1LB0RG_0LA---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RD_0RA0LG_1RB0LG_0RA---_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16212_01 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LD_0LA0RG_1LB0RG_0LA---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RD_0RA0LG_1RB0LG_0RA---_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16212_02 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LD_0LA1RD_1LB0RF_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RD_0RA1LD_1RB0LF_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16212_03 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LD_0LA1RD_1LB0RF_0LA1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RD_0RA1LD_1RB0LF_0RA1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16212_04 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LD_0LA1RD_1LB0RF_0LA1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RD_0RA1LD_1RB0LF_0RA1LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16212_05 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LD_0LA1RD_1LB0RF_0LA1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RD_0RA1LD_1RB0LF_0RA1LG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16212_06 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LD_0LA1RD_1LB0RG_0LA---_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RD_0RA1LD_1RB0LG_0RA---_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16212_07 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LD_0LA1RD_1LB0RG_0LA---_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RD_0RA1LD_1RB0LG_0RA---_0LA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16212_08 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LD_0LA1RD_1LB0RG_0LA---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RD_0RA1LD_1RB0LG_0RA---_0LC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16212_09 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LD_0LA1RF_1LB1RF_0LA0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RD_0RA1LF_1RB1LF_0RA0RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16212_10 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LF_0LA0LE_1LB1RC_0LA0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RF_0RA0RE_1RB1LC_0RA0LG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16212_11 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LF_0LA0LE_1LB1RC_0LA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RF_0RA0RE_1RB1LC_0RA0LG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16212_12 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LF_0LA0LG_1LB0RD_0LA---_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RF_0RA0RG_1RB0LD_0RA---_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16212_13 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LF_0LA0RG_1LB0RG_0LA---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RF_0RA0LG_1RB0LG_0RA---_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16212_14 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LF_0LA1RD_1LB0RF_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RF_0RA1LD_1RB0LF_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
