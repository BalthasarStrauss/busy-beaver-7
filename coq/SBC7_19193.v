(* SBC7_19193.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19193) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_19193_00 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD0LF_0RE1LG_---1RF_1LC0RB_1RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A B [1] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=01000 d1=11000 d1a=1 *)
Lemma sbc7_19193_01 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD0LF_1LE---_1RA0LF_1LC1LF_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [1] [0] [1] [0] [0;1;0;0;0] [1;1;0;0;0] [1;1;1;0;1] [1] [0;1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_19193_02 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1LF_0LE0LD_1RF1LC_0RA---_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1RF_0RE0RD_1LF1RC_0LA---_0RG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19193_03 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RA_0LE0LD_0LF0LF_1LB1LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LA_0RE0RD_0RF0RF_1RB1RC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19193_04 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RA_0LE0LD_0LF0LF_1LB1LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LA_0RE0RD_0RF0RF_1RB1RC_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19193_05 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RA_0LE0LD_0LF0RD_1LB1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LA_0RE0RD_0RF0LD_1RB1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19193_06 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RA_0LE0LD_0LF0RD_1LB1LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LA_0RE0RD_0RF0LD_1RB1RC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19193_07 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RA_0LE0LD_1RD0LF_1LB1LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LA_0RE0RD_1LD0RF_1RB1RC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19193_08 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RA_0LE0LD_1RD0LF_1LB1LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LA_0RE0RD_1LD0RF_1RB1RC_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19193_09 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RA_0RE---_1RC0LF_1LE1RF_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_19193_10 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LC_1LE---_1LG0LF_0RE1LA_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_1LD0RC_1RE---_1RG0RF_0LE1RA_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_19193_11 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LC_1LE---_1LG0LF_1RB1LA_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_1LD0RC_1RE---_1RG0RF_1LB1RA_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19193_12 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LC1RE_1LF---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=011 d1a=011 *)
Lemma sbc7_19193_13 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LC1RE_1LF0RB_1LC1LF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [1] [0] [1] [0] [1;0;0] [0;1;1] [1;1;1] [0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_19193_14 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LC1RE_1LF1LE_1RA1LE_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.
