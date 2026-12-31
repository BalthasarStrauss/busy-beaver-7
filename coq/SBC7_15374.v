(* SBC7_15374.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15374) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15374_00 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RE_1RE1RF_0RF0LF_1LC1RG_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15374_01 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RE_1RE1RF_0RF0LF_1LC1RG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15374_02 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RE_1RE1RF_0RF0LF_1LC1RG_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15374_03 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RF_0RE0LB_1LF0RC_0LG1RE_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD0LF_0LE0RB_1RF0LC_0RG1LE_1LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15374_04 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RF_0RE0LB_1LF0RF_0LG0RF_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD0LF_0LE0RB_1RF0LF_0RG0LF_1LD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15374_05 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RF_0RE0LB_1LF0RF_0LG0RF_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD0LF_0LE0RB_1RF0LF_0RG0LF_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15374_06 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RF_0RE0LB_1LF0RF_0LG1LD_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD0LF_0LE0RB_1RF0LF_0RG1RD_1LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15374_07 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RF_1LE0LB_1RC1LB_0RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD0LF_1RE0RB_1LC1RB_0LG0LF_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15374_08 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RF_1LE0LB_1RF0LF_0RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD0LF_1RE0RB_1LF0RF_0LG0LF_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15374_09 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RF_1LE0LB_1RF1LB_0RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD0LF_1RE0RB_1LF1RB_0LG0LF_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15374_10 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RG_0RE0LB_1LF0RF_0LG0RF_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0RD0LG_0LE0RB_1RF0LF_0RG0LF_1LD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15374_11 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RG_1RE0LE_0RF0RB_1LG1RD_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15374_12 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RG_1RE0RB_0RF0LC_1LC1RD_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15374_13 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0RG_1RE0RB_0RF0LC_1RA1RD_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15374_14 : ~halts (TM_from_str "1RB1LC_0LA---_0LD1LD_1RE1RG_1RF0RC_0RA0RD_0RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
