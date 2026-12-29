(* SBC7_7107.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7107) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7107_00 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LE0RD_0RA1LB_1LF---_1LG0RG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RE0LD_0LA1RB_1RF---_1RG0LG_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7107_01 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LE1LD_0RE---_0LG0RF_0RA1LC_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RE1RD_0LE---_0RG0LF_0LA1RC_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7107_02 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LF1LD_0LE1RC_1LF---_1LG0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RF1RD_0RE1LC_1RF---_1RG0LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7107_03 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF0LD_0RA1LC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF0RD_0LA1RC_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7107_04 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF0LD_0RA1LC_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF0RD_0LA1RC_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7107_05 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF0LG_0RA1LC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF0RG_0LA1RC_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7107_06 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF0RD_0RA0LB_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF0LD_0LA0RB_0RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7107_07 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF0RD_0RA0LB_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF0LD_0LA0RB_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7107_08 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF0RD_0RA0LB_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF0LD_0LA0RB_0RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7107_09 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF0RF_0RA0LB_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF0LF_0LA0RB_0RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7107_10 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF0RF_0RA0LB_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF0LF_0LA0RB_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7107_11 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF0RF_0RA0LB_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF0LF_0LA0RB_0RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7107_12 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF0RG_0RA0LB_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF0LG_0LA0RB_0RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7107_13 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF0RG_0RA0LB_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF0LG_0LA0RB_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7107_14 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF0RG_0RA0LB_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF0LG_0LA0RB_0RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.
