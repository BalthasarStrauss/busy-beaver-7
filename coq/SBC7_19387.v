(* SBC7_19387.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19387) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19387_00 : ~halts (TM_from_str "1RB1LC_0LA---_0RD0LE_1RE1LD_1LF0RC_0LG0LB_0RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0LD0RE_1LE1RD_1RF0LC_0RG0RB_0LC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E B E [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_19387_01 : ~halts (TM_from_str "1RB1LC_0LA---_0RD0LE_1RE1LD_1LF0RC_0LG0LB_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0LD0RE_1LE1RD_1RF0LC_0RG0RB_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A F [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_19387_02 : ~halts (TM_from_str "1RB1LC_0LA---_0RD0LE_1RE1LD_1LF0RC_0LG0LB_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0LD0RE_1LE1RD_1RF0LC_0RG0RB_0LD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A F [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19387_03 : ~halts (TM_from_str "1RB1LC_0LA---_0RD0LE_1RE1LD_1LF0RC_0LG0LB_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0LD0RE_1LE1RD_1RF0LC_0RG0RB_0LD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E B E [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19387_04 : ~halts (TM_from_str "1RB1LC_0LA---_0RD0LE_1RE1LD_1LF0RC_1LG0LB_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0LD0RE_1LE1RD_1RF0LC_1RG0RB_1LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E B E [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19387_05 : ~halts (TM_from_str "1RB1LC_0LA---_0RD1LD_1RF0LE_1LD0LC_1RA1RG_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19387_06 : ~halts (TM_from_str "1RB1LC_0LA---_0RD1LD_1RG0LE_1LF0LC_0RC0LC_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19387_07 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_1RE0RA_0RG1RF_1RE0RE_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19387_08 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_1RE0RA_1RG1RF_1RE0RE_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19387_09 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE0RA_0RB1RF_0RG0RE_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19387_10 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE0RA_0RB1RF_0RG0RE_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19387_11 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE0RA_0RB1RF_0RG0RE_1RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19387_12 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE0RA_1LC1RF_0RG0RE_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19387_13 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE0RA_1RB1RF_0RG0RE_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19387_14 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE0RG_0RB1RF_0RD0RE_0LD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
