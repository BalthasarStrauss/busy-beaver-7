(* SBC7_16688.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16688) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_16688_00 : ~halts (TM_from_str "1RB1RC_0LC0LG_1RD1LB_0RE0RG_1LF1RC_0LB---_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16688_01 : ~halts (TM_from_str "1RB1RC_0LC0LG_1RE1LD_0LB0RB_0RF---_0RA0RE_0LF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16688_02 : ~halts (TM_from_str "1RB1RC_0LC0LG_1RE1LD_1LE0LF_0RA1LB_0LC---_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RG_1LE1RD_1RE0RF_0LA1RB_0RC---_1LA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16688_03 : ~halts (TM_from_str "1RB1RC_0LC0LG_1RF0RD_0LE---_1LB1LG_0RE0RF_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16688_04 : ~halts (TM_from_str "1RB1RC_0LC0LG_1RF0RD_0LE---_1LB1LG_0RE0RG_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_16688_05 : ~halts (TM_from_str "1RB1RC_0LC0LG_1RF1LD_1RE0LB_1RA0RB_0RE---_0RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E A [0] [0] [1;0;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16688_06 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RF0LD_0LE---_1RC1LB_1LD0RG_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0LF0RD_0RE---_1LC1RB_1RD0LG_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16688_07 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RF0LD_0LE---_1RC1LB_1LD0RG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0LF0RD_0RE---_1LC1RB_1RD0LG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16688_08 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RF0LD_0LE---_1RC1LB_1LD0RG_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0LF0RD_0RE---_1LC1RB_1RD0LG_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16688_09 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RF0LD_0LE---_1RC1LB_1LD1RG_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0LF0RD_0RE---_1LC1RB_1RD1LG_0RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16688_10 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RF0LD_0LE---_1RC1LB_1LD1RG_0RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0LF0RD_0RE---_1LC1RB_1RD1LG_0LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16688_11 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RF0LD_0LE---_1RC1LB_1LG0RG_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0LF0RD_0RE---_1LC1RB_1RG0LG_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16688_12 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RF0LD_0LE---_1RC1LB_1LG0RG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0LF0RD_0RE---_1LC1RB_1RG0LG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16688_13 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RF0LD_0LE---_1RC1LB_1LG0RG_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0LF0RD_0RE---_1LC1RB_1RG0LG_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16688_14 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RF0LD_0LE1LG_1RC1LB_1LD0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0LF0RD_0RE1RG_1LC1RB_1RD0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
