(* SBC7_15736.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15736) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_15736_00 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0LB_1LE1RB_1LF0LG_0LA0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0RB_1RE1LB_1RF0RG_0RA0LE_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15736_01 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0LG_1LE1RB_0LF---_0LA0LE_0RG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0RG_1RE1LB_0RF---_0RA0RE_0LG1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_15736_02 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0RD_1LE0LG_0LF0LA_1RD0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0LD_1RE0RG_0RF0RA_1LD0RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15736_03 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0RD_1LE1LG_0LF0RA_0LA0LE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0LD_1RE1RG_0RF0LA_0RA0RE_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15736_04 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0RD_1LE1RB_0LF---_0LA1LG_0RG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0LD_1RE1LB_0RF---_0RA1RG_0LG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15736_05 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0RD_1LE1RB_1LF---_0LA1RG_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0LD_1RE1LB_1RF---_0RA1LG_0RF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_15736_06 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0RD_1LE1RB_1LF0LG_0LA1RE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0LD_1RE1LB_1RF0RG_0RA1LE_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15736_07 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0RE_1LE0LG_0LF1LC_0LA0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0LE_1RE0RG_0RF1RC_0RA0RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_15736_08 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0RE_1LE1LA_0LF0LG_0LA0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0LE_1RE1RA_0RF0RG_0RA0RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15736_09 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0RE_1LE1LG_0LF1RB_0LA0LE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0LE_1RE1RG_0RF1LB_0RA0RE_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15736_10 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0RG_1LE1LG_0LF---_0LA0LE_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0LG_1RE1RG_0RF---_0RA0RE_1RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15736_11 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0RG_1LE1RB_0LF---_0LA0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0LG_1RE1LB_0RF---_0RA0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15736_12 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD1LG_1LE1RB_0LF---_0LA0LE_0RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD1RG_1RE1LB_0RF---_0RA0RE_0LG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15736_13 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD1RE_1LE1RB_0LF1LG_0LA0LE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD1LE_1RE1LB_0RF1RG_0RA0RE_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15736_14 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD1RF_1LE1RB_0LF---_0LA0LG_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD1LF_1RE1LB_0RF---_0RA0RG_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
