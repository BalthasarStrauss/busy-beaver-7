(* SBC7_13406.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13406) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13406_00 : ~halts (TM_from_str "1RB0LC_0LC0RG_0LF1RD_1RE0LF_1LD0RA_1LD0RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13406_01 : ~halts (TM_from_str "1RB0LC_0LC0RG_1LA0RD_1LE0RF_1RD0LF_0RB0LC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13406_02 : ~halts (TM_from_str "1RB0LC_0LC0RG_1LA1LD_0RD1RE_0RF0RF_0RB0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13406_03 : ~halts (TM_from_str "1RB0LC_0LC0RG_1LA1LD_0RD1RE_0RF0RF_0RB0LF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13406_04 : ~halts (TM_from_str "1RB0LC_0LC0RG_1LA1LD_0RD1RE_1LD0RF_0RB0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13406_05 : ~halts (TM_from_str "1RB0LC_0LC0RG_1LA1RD_1LD1RE_1LA0RF_0RB0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13406_06 : ~halts (TM_from_str "1RB0LC_0LC0RG_1LA1RD_1LD1RE_1LF0RF_0RB0LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13406_07 : ~halts (TM_from_str "1RB0LC_0LC0RG_1LA1RD_1RE0RE_0RB0LF_0RA1LF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_13406_08 : ~halts (TM_from_str "1RB0LC_0LC0RG_1LF1LD_0LE---_1LB0RC_1RB1RA_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LG_1RF1RD_0RE---_1RB0LC_1LB1LA_0LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_13406_09 : ~halts (TM_from_str "1RB0LC_0LC0RG_1LF1LD_0LE---_1LB0RC_1RB1RA_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LG_1RF1RD_0RE---_1RB0LC_1LB1LA_0LE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13406_10 : ~halts (TM_from_str "1RB0LC_0LC0RG_1RE1LD_0LE1LG_1RF0LB_1LA0LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LG_1LE1RD_0RE1RG_1LF0RB_1RA0RB_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13406_11 : ~halts (TM_from_str "1RB0LC_0LC1LA_0LD0RC_0RE0LG_1RF0LC_1LD1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RA_0RD0LC_0LE0RG_1LF0RC_1RD1LB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13406_12 : ~halts (TM_from_str "1RB0LC_0LC1LA_0LD0RC_0RE0LG_1RF0RB_1LD1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RA_0RD0LC_0LE0RG_1LF0LB_1RD1LB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13406_13 : ~halts (TM_from_str "1RB0LC_0LC1LA_0LD0RC_0RE0LG_1RF1RB_1LD1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RA_0RD0LC_0LE0RG_1LF1LB_1RD1LB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13406_14 : ~halts (TM_from_str "1RB0LC_0LC1LA_0LF0RD_1RE0LC_1LF1RB_0RD0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RA_0RF0LD_1LE0RC_1RF1LB_0LD0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
