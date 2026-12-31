(* SBC7_16463.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16463) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16463_00 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LD0LG_0LA0RE_1LD---_0LB1LD_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_0RD0RG_0RA0LE_1RD---_0RB1RD_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16463_01 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LD0LG_0LA0RE_1LD0LC_1LD1LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_0RD0RG_0RA0LE_1RD0RC_1RD1RB_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_16463_02 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LD0LG_0LA0RE_1LD0LC_1LE1LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_0RD0RG_0RA0LE_1RD0RC_1RE1RB_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_16463_03 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LD0LG_0LA0RE_1LD0LC_1LE1RB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_0RD0RG_0RA0LE_1RD0RC_1RE1LB_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_16463_04 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LD0LG_0LA0RE_1LD0LC_1LE1RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_0RD0RG_0RA0LE_1RD0RC_1RE1LC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16463_05 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LD1LE_1LE0RD_0LA0RE_0LB0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_0RD1RE_1RE0LD_0RA0LE_0RB0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16463_06 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LD1LE_1LE0RD_0LA0RE_0LB1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_0RD1RE_1RE0LD_0RA0LE_0RB1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16463_07 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LD1LE_1LE0RD_0LA0RE_0LB1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_0RD1RE_1RE0LD_0RA0LE_0RB1RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16463_08 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LD1LE_1LE0RD_0LA0RE_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_0RD1RE_1RE0LD_0RA0LE_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16463_09 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LD1LE_1LE0RD_0LA0RE_0LB1RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_0RD1RE_1RE0LD_0RA0LE_0RB1LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16463_10 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LD1LF_1LE0RD_0LA0RE_0LB0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_0RD1RF_1RE0LD_0RA0LE_0RB0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16463_11 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LD1LG_0LA0RE_1LD---_0LB1LD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_0RD1RG_0RA0LE_1RD---_0RB1RD_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16463_12 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LD1LG_1LE0RD_0LA---_0LB1LE_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_0RD1RG_1RE0LD_0RA---_0RB1RE_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100 d1=101 d1a=- *)
Lemma sbc7_16463_13 : ~halts (TM_from_str "1RB1LF_1RC0LG_0RD0RB_1RE---_1LA1RA_1LB0RC_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G A E [0] [1] [1] [1] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100 d1=101 d1a=- *)
Lemma sbc7_16463_14 : ~halts (TM_from_str "1RB1LF_1RC0LG_0RD0RG_1RE---_1LA1RA_1LB0RC_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G A E [0] [1] [1] [1] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.
