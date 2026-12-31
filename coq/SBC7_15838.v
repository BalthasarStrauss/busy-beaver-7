(* SBC7_15838.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15838) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15838_00 : ~halts (TM_from_str "1RB1LE_0LC---_1RG1LD_0LE1RG_0RF0LB_1LB0RD_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_1LG1RD_0RE1LG_0LF0RB_1RB0LD_0LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15838_01 : ~halts (TM_from_str "1RB1LE_0LC0LA_0LA1RD_0RE1LB_1LF0RC_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RA_0RA1LD_0LE1RB_1RF0LC_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15838_02 : ~halts (TM_from_str "1RB1LE_0LC0LA_0LA1RD_0RE1LB_1LF0RC_0LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RA_0RA1LD_0LE1RB_1RF0LC_0RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15838_03 : ~halts (TM_from_str "1RB1LE_0LC0LA_1LB1RD_0RE---_0LF0RG_1RC0LG_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RA_1RB1LD_0LE---_0RF0LG_1LC0RG_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15838_04 : ~halts (TM_from_str "1RB1LE_0LC0LA_1RF0RD_1LA---_1LB0LG_0RG1RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15838_05 : ~halts (TM_from_str "1RB1LE_0LC0LA_1RF1RD_1LE1RC_0LB1RB_0RG---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15838_06 : ~halts (TM_from_str "1RB1LE_0LC0LB_0LA0LD_1RE1LG_0RF---_0RG0RA_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RB_0RA0RD_1LE1RG_0LF---_0LG0LA_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A C [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15838_07 : ~halts (TM_from_str "1RB1LE_0LC0LB_0LA0LD_1RE1LG_0RF---_0RG0RA_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RB_0RA0RD_1LE1RG_0LF---_0LG0LA_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A C [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15838_08 : ~halts (TM_from_str "1RB1LE_0LC0LB_0LA0LD_1RE1LG_0RF---_0RG1LF_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RB_0RA0RD_1LE1RG_0LF---_0LG1RF_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A C [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15838_09 : ~halts (TM_from_str "1RB1LE_0LC0LB_0LA1LD_1RD0RE_0RF0LG_1LC0RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RB_0RA1RD_1LD0LE_0LF0RG_1RC0LA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A C [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15838_10 : ~halts (TM_from_str "1RB1LE_0LC0LB_0LA1RD_0RE0RB_1LF0RC_0LA1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RB_0RA1LD_0LE0LB_1RF0LC_0RA1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15838_11 : ~halts (TM_from_str "1RB1LE_0LC0LB_0LA1RD_0RE1LB_1LF0RC_0LA1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RB_0RA1LD_0LE1RB_1RF0LC_0RA1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15838_12 : ~halts (TM_from_str "1RB1LE_0LC0LB_0LA1RD_0RE1RF_1LC0RC_0RG1LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RB_0RA1LD_0LE1LF_1RC0LC_0LG1RF_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15838_13 : ~halts (TM_from_str "1RB1LE_0LC0LC_0LA1RD_0RE0LB_1LF0RC_0LA1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RC_0RA1LD_0LE0RB_1RF0LC_0RA1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15838_14 : ~halts (TM_from_str "1RB1LE_0LC0LC_0LA1RD_0RE1RF_1LC0RC_---1LG_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RC_0RA1LD_0LE1LF_1RC0LC_---1RG_0LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
