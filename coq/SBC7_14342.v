(* SBC7_14342.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14342) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14342_00 : ~halts (TM_from_str "1RB0LG_0RC0LD_0LD---_0RE1LG_1RF0LA_1LD0RA_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_0RD---_0LE1RG_1LF0RA_1RD0LA_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14342_01 : ~halts (TM_from_str "1RB0LG_0RC0LD_0LD0RA_1LE0LD_1LF1LC_0LA0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_0RD0LA_1RE0RD_1RF1RC_0RA0RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14342_02 : ~halts (TM_from_str "1RB0LG_0RC0LD_0LD0RA_1LE0LD_1LF1LC_0LA0RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_0RD0LA_1RE0RD_1RF1RC_0RA0LE_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14342_03 : ~halts (TM_from_str "1RB0LG_0RC0LD_0LD0RG_1RE0LE_0RF1RC_1LC0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14342_04 : ~halts (TM_from_str "1RB0LG_0RC0LD_0RD0LE_1LE1RG_1RF0RB_---1LA_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101100 d1=101111 d1a=1 *)
Lemma sbc7_14342_05 : ~halts (TM_from_str "1RB0LG_0RC0LD_0RD0LF_1RE0LA_1LD0RG_1RD---_1LC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C G [0] [0] [0;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;1;1] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101100 d1=101111 d1a=1 *)
Lemma sbc7_14342_06 : ~halts (TM_from_str "1RB0LG_0RC0LD_0RD0LF_1RE0LA_1LD1RB_1RD---_1LC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C B [0] [0] [0;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14342_07 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD0LF_0LE0RA_1RF1LC_1RG---_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD0RF_0RE0LA_1LF1RC_1LG---_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14342_08 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD0LG_0LE0RE_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD0RG_0RE0LE_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14342_09 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD0RC_1LE1LF_0RG1RB_0LA---_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD0LC_1RE1RF_0LG1LB_0RA---_1RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14342_10 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD0RF_0LE0RA_1RB1LC_0LE1LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD0LF_0RE0LA_1LB1RC_0RE1RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14342_11 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LA_0LE0RA_1RC1LF_0LB1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RA_0RE0LA_1LC1RF_0RB1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14342_12 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LA_0LE0RE_1RB1LF_0LB1RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RA_0RE0LE_1LB1RF_0RB1LC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14342_13 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LA_0RE0RA_0LF1LE_1RB1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RA_0LE0LA_0RF1RE_1LB1RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14342_14 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1LE_0LE0RA_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1RE_0RE0LA_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
