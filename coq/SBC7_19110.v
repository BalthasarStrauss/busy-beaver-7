(* SBC7_19110.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19110) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19110_00 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RB0LD_1LE1LB_1LC0LG_1RB---_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1LB0RD_1RE1RB_1RC0RG_1LB---_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19110_01 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RB0LD_1LE1LB_1LC0LG_1RB0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1LB0RD_1RE1RB_1RC0RG_1LB0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19110_02 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RB0LD_1LE1LB_1LC1LG_1RB1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1LB0RD_1RE1RB_1RC1RG_1LB1RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19110_03 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RB0LD_1LE1LB_1LC1LG_1RB1LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1LB0RD_1RE1RB_1RC1RG_1LB1RF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19110_04 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RB0LD_1LE1LB_1LF0LG_1RB0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1LB0RD_1RE1RB_1RF0RG_1LB0RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19110_05 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_0LC1RB_1RA---_1LF1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19110_06 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_0LC1RB_1RA---_1LF1RG_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19110_07 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_0LC1RB_1RA---_1RG1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19110_08 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_0LC1RB_1RA---_1RG1RG_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19110_09 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LE1RD_1LC1LE_0RA1LF_1LA0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RE1LD_1RC1RE_0LA1RF_1RA0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19110_10 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LE1RD_1LE0LC_0RA1LF_1LA0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RE1LD_1RE0RC_0LA1RF_1RA0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19110_11 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LE1RD_1LE1LE_0RA1LF_1LA0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RE1LD_1RE1RE_0LA1RF_1RA0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_19110_12 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RA0LD_0LE---_1LF0LB_1RB0LG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LC_0LA0RD_0RE---_1RF0RB_1LB0RG_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_19110_13 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RA0LD_0LE---_1LF0LC_1RB0LG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LC_0LA0RD_0RE---_1RF0RC_1LB0RG_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19110_14 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RE0LD_0RB1LE_0LG1RA_1RC---_0LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
