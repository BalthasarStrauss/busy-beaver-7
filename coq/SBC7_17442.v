(* SBC7_17442.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17442) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17442_00 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LB_0LF0LB_0RG0LD_1RG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RB_0RF0RB_0LG0RD_1LG1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17442_01 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1LF_0LF0LB_0RG0LD_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1RF_0RF0RB_0LG0RD_1LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_17442_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA1RD_1LF0RG_0RE0LG_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA1LD_1RF0LG_0LE0RG_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D G E [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17442_03 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RE_0LA---_1LF1RG_0LG0RA_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LE_0RA---_1RF1LG_0RG0LA_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G F E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17442_04 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RE_0LA0RD_1LF0RD_0LG---_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LE_0RA0LD_1RF0LD_0RG---_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17442_05 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RG_0LA1LB_0LF0RC_0RC0LD_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LG_0RA1RB_0RF0LC_0LC0RD_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17442_06 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RC_1LA0RF_1LB1LG_0RB0LA_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LC_1RA0LF_1RB1RG_0LB0RA_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_17442_07 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RD_0LA0RG_1LF1LB_0LA0LG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LD_0RA0LG_1RF1RB_0RA0RG_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_17442_08 : ~halts (TM_from_str "1RB1LE_0RC0LA_1LD1RC_0LA1RB_1LF0RD_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RA_1RD1LC_0RA1LB_1RF0LD_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17442_09 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD1LC_1LA0LG_0LF0LB_0LA1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD1RC_1RA0RG_0RF0RB_0RA1RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17442_10 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD1LC_1LA0LG_0LF0RC_0LA1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD1RC_1RA0RG_0RF0LC_0RA1RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17442_11 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD1RA_1LA0RG_1LF0RG_0LA0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD1LA_1RA0LG_1RF0LG_0RA0RD_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17442_12 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD1RB_1LA1LG_0LF1RD_0LA1LD_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD1LB_1RA1RG_0RF1LD_0RA1RD_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17442_13 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD0RE_0LA---_1LF1RG_0LB1RB_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD0LE_0RA---_1RF1LG_0RB1LB_0RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17442_14 : ~halts (TM_from_str "1RB1LE_0RC0LD_0LD0RF_0RE0LG_1LF0LB_0LA1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_0RD0LF_0LE0RG_1RF0RB_0RA1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
