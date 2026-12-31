(* SBC7_15378.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15378) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_15378_00 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RF_1LE1LB_1RC0LB_0LG1RG_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LF_1RE1RB_1LC0RB_0RG1LG_0LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D A [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15378_01 : ~halts (TM_from_str "1RB1LC_0LA---_1LD1LE_0LE0RF_1RF1RB_0RC0LG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD1RE_0RE0LF_1LF1LB_0LC0RG_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15378_02 : ~halts (TM_from_str "1RB1LC_0LA---_1LD1LG_1RE1LF_1LA0RD_1RE0LC_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD1RG_1LE1RF_1RA0LD_1LE0RC_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15378_03 : ~halts (TM_from_str "1RB1LC_0LA---_1LD1RF_0LE0RE_1RF1LG_0RC0LD_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD1LF_0RE0LE_1LF1RG_0LC0RD_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15378_04 : ~halts (TM_from_str "1RB1LC_0LA---_1LD1RF_0LE0RF_1RF1RB_0RC0LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD1LF_0RE0LF_1LF1LB_0LC0RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15378_05 : ~halts (TM_from_str "1RB1LC_0LA---_1LD1RG_1RE0LC_0RA1RF_0LA0RD_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15378_06 : ~halts (TM_from_str "1RB1LC_0LA---_1LD1RG_1RE0LC_0RA1RF_0LA0RD_0RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15378_07 : ~halts (TM_from_str "1RB1LC_0LA---_1LD1RG_1RE0LC_0RA1RF_0LA0RD_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15378_08 : ~halts (TM_from_str "1RB1LC_0LA---_1RA0LD_0RE0LB_1LF0RF_0LG0RF_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LA0RD_0LE0RB_1RF0LF_0RG0LF_1LD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15378_09 : ~halts (TM_from_str "1RB1LC_0LA---_1RA0LD_0RE0LB_1LF0RF_0LG0RF_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LA0RD_0LE0RB_1RF0LF_0RG0LF_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15378_10 : ~halts (TM_from_str "1RB1LC_0LA---_1RA0LD_0RE0LB_1LF0RF_0LG1LD_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LA0RD_0LE0RB_1RF0LF_0RG1RD_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15378_11 : ~halts (TM_from_str "1RB1LC_0LA---_1RA0LD_0RE0LB_1LF0RF_0LG1LD_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LA0RD_0LE0RB_1RF0LF_0RG1RD_1LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15378_12 : ~halts (TM_from_str "1RB1LC_0LA---_1RA0LD_0RE0LB_1LF0RF_0LG1RD_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LA0RD_0LE0RB_1RF0LF_0RG1LD_1LD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15378_13 : ~halts (TM_from_str "1RB1LC_0LA---_1RA0LD_1RE0RF_1LD1RG_0LA1LE_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15378_14 : ~halts (TM_from_str "1RB1LC_0LA---_1RC0LD_1LE1RE_0RF1RA_0RG0LA_1RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.
