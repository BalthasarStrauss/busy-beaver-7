(* SBC7_16162.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16162) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16162_00 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RG_0LA---_0LF0RB_0RC0LD_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LG_0RA---_0RF0LB_0LC0RD_0RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16162_01 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RG_0LA---_0LF0RB_0RG0LD_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LG_0RA---_0RF0LB_0LG0RD_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16162_02 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RG_0LA---_0LF0RC_0RC0LD_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LG_0RA---_0RF0LC_0LC0RD_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16162_03 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RG_0LA---_0LF0RC_0RG0LD_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LG_0RA---_0RF0LC_0LG0RD_0RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_16162_04 : ~halts (TM_from_str "1RB1LE_0RC0RD_1RD---_0RE1RF_0LF0RB_0LA0RG_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1LD---_0LE1LF_0RF0LB_0RA0LG_1RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16162_05 : ~halts (TM_from_str "1RB1LE_0RC0RD_1RD0LD_0LA0LG_1LF0RB_0RC1LD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1LD0RD_0RA0RG_1RF0LB_0LC1RD_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_16162_06 : ~halts (TM_from_str "1RB1LE_0RC0RD_1RD0LE_1LC0RB_1LF---_1LG0RA_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D B [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_16162_07 : ~halts (TM_from_str "1RB1LE_0RC0RD_1RD0RG_0LA1LF_0LD0RB_0LA1RF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1LD0LG_0RA1RF_0RD0LB_0RA1LF_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_16162_08 : ~halts (TM_from_str "1RB1LE_0RC0RE_0LD1RB_1LA0RG_1LD0RF_0LA1LB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_0RD1LB_1RA0LG_1RD0LF_0RA1RB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_16162_09 : ~halts (TM_from_str "1RB1LE_0RC0RE_0LD1RB_1LA0RG_1LD0RF_0LA1RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_0RD1LB_1RA0LG_1RD0LF_0RA1LB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_16162_10 : ~halts (TM_from_str "1RB1LE_0RC0RE_0RD---_1LA0RA_0LF1RF_0RG0LD_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_0LD---_1RA0LA_0RF1LF_0LG0RD_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16162_11 : ~halts (TM_from_str "1RB1LE_0RC0RE_0RD---_1LA0RF_1LF0RG_1LA0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_0LD---_1RA0LF_1RF0LG_1RA0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16162_12 : ~halts (TM_from_str "1RB1LE_0RC0RE_0RD0LB_1LA0RF_1LF0LB_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_0LD0RB_1RA0LF_1RF0RB_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16162_13 : ~halts (TM_from_str "1RB1LE_0RC0RE_0RD0LB_1LA0RF_1LF0LG_0LA0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_0LD0RB_1RA0LF_1RF0RG_0RA0RF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_16162_14 : ~halts (TM_from_str "1RB1LE_0RC0RE_0RD0LB_1LA0RF_1LF1LG_0LA0LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_0LD0RB_1RA0LF_1RF1RG_0RA0RF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.
