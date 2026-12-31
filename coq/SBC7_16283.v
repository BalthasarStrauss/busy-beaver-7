(* SBC7_16283.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16283) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_16283_00 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RB0LD_1RE0LA_0RF1RD_---1RC_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G C [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16283_01 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RD0LC_0LE0RA_0RF0RD_0LB---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16283_02 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RD0LC_0LE0RA_1RF0RD_1LB---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16283_03 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RD1RD_1LG0RE_0LF0RB_0RD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1LD1LD_1RG0LE_0RF0LB_0LD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16283_04 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RE0LD_0RB0LA_0RD0RF_0LA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_16283_05 : ~halts (TM_from_str "1RB1LE_1LC1LA_0LA1LD_1LA0LC_0RF---_0RC0RG_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RA_0RA1RD_1RA0RC_0LF---_0LC0LG_1RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16283_06 : ~halts (TM_from_str "1RB1LE_1LC1LA_0LD1LC_0RA0LB_1RF0LG_1LD0RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RA_0RD1RC_0LA0RB_1LF0RG_1RD0LE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B C [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_16283_07 : ~halts (TM_from_str "1RB1LE_1LC1LA_1LE1LD_1LB0LG_1RF0LB_0RA0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RA_1RE1RD_1RB0RG_1LF0RB_0LA0LD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [1;1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_16283_08 : ~halts (TM_from_str "1RB1LE_1LC1LA_1RB1LD_1LB0LG_1RF0LB_0RA0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RA_1LB1RD_1RB0RG_1LF0RB_0LA0LD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [1;1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16283_09 : ~halts (TM_from_str "1RB1LE_1LC1LA_1RD1LC_1LB0RC_0LD0LF_0LG0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RA_1LD1RC_1RB0LC_0RD0RF_0RG0RA_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16283_10 : ~halts (TM_from_str "1RB1LE_1LC1LA_1RD1LC_1LB0RC_0LD0LF_1LG0LA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RA_1LD1RC_1RB0LC_0RD0RF_1RG0RA_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16283_11 : ~halts (TM_from_str "1RB1LE_1LC1LA_1RD1LC_1LB0RC_0LD0LF_1LG0LA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RA_1LD1RC_1RB0LC_0RD0RF_1RG0RA_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16283_12 : ~halts (TM_from_str "1RB1LE_1LC1LB_0LA1RD_---0RE_0LF1RG_0RB0LC_0RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RB_0RA1LD_---0LE_0RF1LG_0LB0RC_0LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16283_13 : ~halts (TM_from_str "1RB1LE_1LC1LC_1RA0RD_0RE0RD_1LF0LG_0LB---_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RC_1LA0LD_0LE0LD_1RF0RG_0RB---_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16283_14 : ~halts (TM_from_str "1RB1LE_1LC1LD_---1RD_1LG0RE_0LF1RB_0RD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RD_---1LD_1RG0LE_0RF1LB_0LD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
