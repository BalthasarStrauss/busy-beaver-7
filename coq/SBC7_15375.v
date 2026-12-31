(* SBC7_15375.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15375) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15375_00 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LE_1RE1LG_0RF0LC_1LC0RC_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD1RE_1LE1RG_0LF0RC_1RC0LC_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101001 d1a=1 *)
Lemma sbc7_15375_01 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LF_1LE0LA_1RF0RE_0RG1RE_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;0;0;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=1 *)
Lemma sbc7_15375_02 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LF_1LE0LA_1RF0RF_0RG1RE_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=101101 d1a=- *)
Lemma sbc7_15375_03 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LF_1RE0LA_0RF1RD_1RA1RG_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [0;1;0] [1] [1;1;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101001 d1a=- *)
Lemma sbc7_15375_04 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LF_1RE0LA_1RF0RE_0RG1RE_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_15375_05 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LF_1RE0LA_1RF0RF_0RG1RE_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15375_06 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LG_0RE0LF_1LF1LG_0LG0RG_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD1RG_0LE0RF_1RF1RG_0RG0LG_1LD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15375_07 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LG_0RE0LF_1LF1RD_0LG0RG_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD1RG_0LE0RF_1RF1LD_0RG0LG_1LD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15375_08 : ~halts (TM_from_str "1RB1LC_0LA---_0RD0LE_1LE0RE_0LF0RB_1RC1LG_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0LD0RE_1RE0LE_0RF0LB_1LC1RG_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15375_09 : ~halts (TM_from_str "1RB1LC_0LA---_0RD0LE_1LE1RC_0LF0RA_1RC1LG_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0LD0RE_1RE1LC_0RF0LA_1LC1RG_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_15375_10 : ~halts (TM_from_str "1RB1LC_0LA---_0RD0LE_1RE1LD_1LF0RC_0LG0LB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0LD0RE_1LE1RD_1RF0LC_0RG0RB_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A F [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_15375_11 : ~halts (TM_from_str "1RB1LC_0LA---_0RD0LE_1RE1LD_1LF0RC_1LG0LB_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0LD0RE_1LE1RD_1RF0LC_1RG0RB_0LF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A F [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_15375_12 : ~halts (TM_from_str "1RB1LC_0LA---_0RD0LF_1RA0RE_1RC0LA_1RE1LG_1RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [1] [0] [1;0] [0] [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15375_13 : ~halts (TM_from_str "1RB1LC_0LA---_0RD0RG_1RE0LE_0RF0RB_1LG1RD_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15375_14 : ~halts (TM_from_str "1RB1LC_0LA---_0RD0RG_1RE0LE_0RF1RB_1LG1RD_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
