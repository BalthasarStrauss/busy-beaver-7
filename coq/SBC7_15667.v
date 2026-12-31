(* SBC7_15667.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15667) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_15667_00 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD---_1LE0RF_0LF1RG_1LA0RE_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD---_1RE0LF_0RF1LG_1RA0LE_0RF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15667_01 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD0LF_1LE1RC_0LA0RC_0LG0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD0RF_1RE1LC_0RA0LC_0RG0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15667_02 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD0LG_1LE0RE_0LA1RF_0RD0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD0RG_1RE0LE_0RA1LF_0LD0RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15667_03 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD0LG_1LE1LF_0LA0RC_0RB---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD0RG_1RE1RF_0RA0LC_0LB---_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15667_04 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD1LE_1LE0RE_0LA0LF_0RA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD1RE_1RE0LE_0RA0RF_0LA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15667_05 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD1LF_0LE1RC_0RF0LG_1LG0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD1RF_0RE1LC_0LF0RG_1RG0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15667_06 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD1LF_0LE1RC_0RF0LG_1LG0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD1RF_0RE1LC_0LF0RG_1RG0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15667_07 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD1LF_1LE0RE_0LA0LF_0RA0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD1RF_1RE0LE_0RA0RF_0LA0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15667_08 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD1LG_1LE0RE_0LA0LF_0RA---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD1RG_1RE0LE_0RA0RF_0LA---_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15667_09 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD1LG_1LE0RF_0LA0LC_0LA1RC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD1RG_1RE0LF_0RA0RC_0RA1LC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15667_10 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LB0RD_1LE0RE_0LA0RF_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_1RB0LD_1RE0LE_0RA0LF_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15667_11 : ~halts (TM_from_str "1RB1LD_0LC---_0LA1RD_0LE0LB_1RF0RE_0RG1LD_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC---_0RA1LD_0RE0RB_1LF0LE_0LG1RD_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15667_12 : ~halts (TM_from_str "1RB1LD_0LC---_0LA1RD_1LE1LG_1RD0RF_1LC0RD_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC---_0RA1LD_1RE1RG_1LD0LF_1RC0LD_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15667_13 : ~halts (TM_from_str "1RB1LD_0LC---_0LA1RD_1LE1LG_1RE0RF_1LC0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC---_0RA1LD_1RE1RG_1LE0LF_1RC0LD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_15667_14 : ~halts (TM_from_str "1RB1LD_0LC---_0LD0RC_1LE0RG_1RF0LA_1RD1RE_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.
