(* SBC7_16076.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16076) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16076_00 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA1LB_0LB1LG_0LA1LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LD_0RA1RB_0RB1RG_0RA1RD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16076_01 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA1LB_0LB1LG_0LA1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LD_0RA1RB_0RB1RG_0RA1LB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16076_02 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA1LB_0LB1LG_0LA1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LD_0RA1RB_0RB1RG_0RA1LC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16076_03 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA1LB_0LB1LG_0LA1RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LD_0RA1RB_0RB1RG_0RA1LG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16076_04 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA1LB_0LB1LG_0LG---_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LD_0RA1RB_0RB1RG_0RG---_0LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B G [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16076_05 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA1LB_0LB1RF_0LA0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LD_0RA1RB_0RB1LF_0RA0RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16076_06 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA1LB_0LB1RF_0LA1LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LD_0RA1RB_0RB1LF_0RA1RG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16076_07 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA1LB_0LB1RG_0LA---_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LD_0RA1RB_0RB1LG_0RA---_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16076_08 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA1LB_0LB1RG_0RG---_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LD_0RA1RB_0RB1LG_0LG---_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16076_09 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA1LB_0LB1RG_0RG---_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LD_0RA1RB_0RB1LG_0LG---_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16076_10 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA1LB_0RF0RD_0LA1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LD_0RA1RB_0LF0LD_0RA1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16076_11 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA1LB_0RF1LB_0LA1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LD_0RA1RB_0LF1RB_0RA1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16076_12 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA1LB_0RF1LD_0LA1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LD_0RA1RB_0LF1RD_0RA1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16076_13 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA1LB_0RF1LF_0LA1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LD_0RA1RB_0LF1RF_0RA1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16076_14 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA1LB_1LF0RD_0LA1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LD_0RA1RB_1RF0LD_0RA1LG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
