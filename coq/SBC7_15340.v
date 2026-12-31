(* SBC7_15340.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15340) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15340_00 : ~halts (TM_from_str "1RB1LB_0RC---_1LD1RC_0LA0LE_1LF0RD_0RG0LG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_1RD1LC_0RA0RE_1RF0LD_0LG0RG_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15340_01 : ~halts (TM_from_str "1RB1LB_0RC---_1LD1RC_0LA0LE_1LF0RD_1LB0LG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_1RD1LC_0RA0RE_1RF0LD_1RB0RG_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15340_02 : ~halts (TM_from_str "1RB1LB_0RC---_1LD1RC_0LA0LE_1LF0RD_1RC0LG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_1RD1LC_0RA0RE_1RF0LD_1LC0RG_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15340_03 : ~halts (TM_from_str "1RB1LB_0RC---_1LD1RC_0LA0LE_1LF0RD_1RC0LG_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_1RD1LC_0RA0RE_1RF0LD_1LC0RG_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15340_04 : ~halts (TM_from_str "1RB1LB_0RC---_1RD0LF_1RE1RD_1LC0LC_0LG1RG_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_1LD0RF_1LE1LD_1RC0RC_0RG1LG_0LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15340_05 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LG_0LE0LD_0RF1LC_0LA1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RG_0RE0RD_0LF1RC_0RA1LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15340_06 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0RF_0LE0LG_0RF1LC_0LA1RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0LF_0RE0RG_0LF1RC_0RA1LF_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15340_07 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0RF_0LE0LG_1RB1LC_0LA1RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0LF_0RE0RG_1LB1RC_0RA1LF_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15340_08 : ~halts (TM_from_str "1RB1LB_0RC0LB_1LD1RE_0LA---_1LA1RF_1RG0RB_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15340_09 : ~halts (TM_from_str "1RB1LB_0RC0LB_1LD1RE_0LA---_1LC1RF_1RG0RB_0RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15340_10 : ~halts (TM_from_str "1RB1LB_0RC0LB_1LD1RE_0LA---_1LC1RF_1RG0RB_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15340_11 : ~halts (TM_from_str "1RB1LB_0RC0LB_1LD1RE_0LA---_1RF0LA_1RG0RB_0RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15340_12 : ~halts (TM_from_str "1RB1LB_0RC0LB_1LD1RE_0LA---_1RF0LA_1RG0RB_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15340_13 : ~halts (TM_from_str "1RB1LB_0RC0LB_1LD1RE_0LA---_1RF0LC_1RG0RB_0RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15340_14 : ~halts (TM_from_str "1RB1LB_0RC0LB_1LD1RE_0LA---_1RF0LC_1RG0RB_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.
