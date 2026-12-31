(* SBC7_16257.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16257) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16257_00 : ~halts (TM_from_str "1RB1LE_1LC---_1RF1RD_0RD0LA_0LC1LC_1RG0RE_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16257_01 : ~halts (TM_from_str "1RB1LE_1LC---_1RF1RD_1RD0LA_0LC1LC_1RG0RE_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16257_02 : ~halts (TM_from_str "1RB1LE_1LC0LA_---1RD_1RF0LA_1LD0LG_1RE0RF_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RA_---1LD_1LF0RA_1RD0RG_1LE0LF_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16257_03 : ~halts (TM_from_str "1RB1LE_1LC0LA_0LA1RD_---0RE_0LF0RG_0RB0LC_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RA_0RA1LD_---0LE_0RF0LG_0LB0RC_1RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16257_04 : ~halts (TM_from_str "1RB1LE_1LC0LA_0LA1RD_---0RE_0LF0RG_0RB0LC_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RA_0RA1LD_---0LE_0RF0LG_0LB0RC_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_16257_05 : ~halts (TM_from_str "1RB1LE_1LC0LA_0LD0LB_1RA0LF_1LC1RF_---0RG_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RA_0RD0RB_1LA0RF_1RC1LF_---0LG_1LD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_16257_06 : ~halts (TM_from_str "1RB1LE_1LC0LA_0LD0LB_1RA0LF_1LC1RF_---0RG_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RA_0RD0RB_1LA0RF_1RC1LF_---0LG_1LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16257_07 : ~halts (TM_from_str "1RB1LE_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16257_08 : ~halts (TM_from_str "1RB1LE_1LC0LA_0LD0RC_1RE1LF_0RB0LG_0LE0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RA_0RD0LC_1LE1RF_0LB0RG_0RE0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16257_09 : ~halts (TM_from_str "1RB1LE_1LC0LB_1LE1RD_1RA0RC_1LF1LG_---0LG_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16257_10 : ~halts (TM_from_str "1RB1LE_1LC0LC_0LA1RD_0LB0RE_1LF0RF_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RC_0RA1LD_0RB0LE_1RF0LF_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16257_11 : ~halts (TM_from_str "1RB1LE_1LC0LC_0LA1RD_0LE0RE_0LF0RC_0RB1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RC_0RA1LD_0RE0LE_0RF0LC_0LB1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16257_12 : ~halts (TM_from_str "1RB1LE_1LC0LC_0LA1RD_1LC0RE_0LF0RC_0RD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RC_0RA1LD_1RC0LE_0RF0LC_0LD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16257_13 : ~halts (TM_from_str "1RB1LE_1LC0LC_0LA1RD_1LD0RE_0LF1RB_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RC_0RA1LD_1RD0LE_0RF1LB_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16257_14 : ~halts (TM_from_str "1RB1LE_1LC0LC_0LA1RD_1LD0RE_0LF1RB_0RB1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RC_0RA1LD_1RD0LE_0RF1LB_0LB1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
