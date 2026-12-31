(* SBC7_16776.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16776) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16776_00 : ~halts (TM_from_str "1RB1RC_1LC0LG_0LF1LD_0RE0LC_1RA0LB_1LE0RE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RG_0RF1RD_0LE0RC_1LA0RB_1RE0LE_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16776_01 : ~halts (TM_from_str "1RB1RC_1LC0LG_0RE1RD_0LB0LE_1RG0LF_1LG---_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RG_0LE1LD_0RB0RE_1LG0RF_1RG---_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B G [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_16776_02 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RE0LD_0RE1LE_0LB0RF_1RA1RC_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16776_03 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RE0RD_0LD1LB_1RD1RF_0RC0RE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_16776_04 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LF1LD_1RA0LE_1LC1LE_1LG0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_0RF1RD_1LA0RE_1RC1RE_1RG0LC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16776_05 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RD0LD_1LE0LF_1LA0LG_0RE---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_0LD0RD_1RE0RF_1RA0RG_0LE---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16776_06 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RF1LD_0LE---_1RC1LB_1RG0LD_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_0LF1RD_0RE---_1LC1RB_1LG0RD_0RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16776_07 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RF1LD_0LE---_1RC1LB_1RG0LG_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_0LF1RD_0RE---_1LC1RB_1LG0RG_0RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_16776_08 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RG0LD_1LE1LB_1LF1LB_0RB---_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_0LG0RD_1RE1RB_1RF1RB_0LB---_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16776_09 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RB0LD_1LE1LA_0LF0LG_1LB---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_1LB0RD_1RE1RA_0RF0RG_1RB---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16776_10 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RB0LD_1LE1LB_0RA0LF_0LC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_1LB0RD_1RE1RB_0LA0RF_0RC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16776_11 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RB0LD_1LE1LB_0RD0LF_0LC1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_1LB0RD_1RE1RB_0LD0RF_0RC1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16776_12 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RB0LD_1LE1LB_0RD0LF_0LG0LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_1LB0RD_1RE1RB_0LD0RF_0RG0RC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16776_13 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RB0LD_1LE1LB_1LA0LF_0LC0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_1LB0RD_1RE1RB_1RA0RF_0RC0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16776_14 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RB0LD_1LE1LB_1LA0LF_0LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_1LB0RD_1RE1RB_1RA0RF_0RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
