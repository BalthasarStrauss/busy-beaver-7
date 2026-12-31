(* SBC7_13827.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13827) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_13827_00 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RE0LD_1LE0RC_0RF1LG_1LD1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1LE0RD_1RE0LC_0LF1RG_1RD1LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13827_01 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RE1RD_0LA---_0RF0RG_1LB1RC_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13827_02 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RE1RD_0LA---_1RF1LB_1LG0LB_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13827_03 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RE1RD_0LA0RB_0RF1LD_1LB1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13827_04 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RE1RD_0RB0RD_1LA1LF_0RG---_1RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13827_05 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RE1RD_1RE1LF_1LC0RA_1LC0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13827_06 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RF0LD_0LE---_0RF1LB_1LA0RD_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1LF0RD_0RE---_0LF1RB_1RA0LD_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13827_07 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RF0LD_0LE---_0RF1LB_1LA0RF_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1LF0RD_0RE---_0LF1RB_1RA0LF_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13827_08 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RF0LD_0LE---_0RF1LG_1LA0RD_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1LF0RD_0RE---_0LF1RG_1RA0LD_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13827_09 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RF0LD_0LE---_0RF1LG_1LA0RF_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1LF0RD_0RE---_0LF1RG_1RA0LF_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13827_10 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RF0LD_0LE---_1RC1LB_1LA1LB_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1LF0RD_0RE---_1LC1RB_1RA1RB_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13827_11 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RF0LD_0LE---_1RC1LB_1LA1LG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1LF0RD_0RE---_1LC1RB_1RA1RG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13827_12 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RF0RD_1LE0LG_0LC0RA_0LF1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1LF0LD_1RE0RG_0RC0LA_0RF1RA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13827_13 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RF0RD_1LE0RF_0LC0RA_0LF1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_1LF0LD_1RE0LF_0RC0LA_0RF1RA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13827_14 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RG1LD_1RA1RE_0RB1LF_0LE0LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
