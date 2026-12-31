(* SBC7_14723.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14723) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14723_00 : ~halts (TM_from_str "1RB0RD_0LC0RF_0RF0LD_0LE1LG_1RC1LB_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LF_0LF0RD_0RE1RG_1LC1RB_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14723_01 : ~halts (TM_from_str "1RB0RD_0LC0RF_1LA0RD_1LE0LF_0RB---_1LC1RG_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_14723_02 : ~halts (TM_from_str "1RB0RD_0LC0RF_1LA1LD_0LE0LG_1LB0RC_0RE0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LF_1RA1RD_0RE0RG_1RB0LC_0LE0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14723_03 : ~halts (TM_from_str "1RB0RD_0LC0RF_1LA1RD_0RE1LB_0RB0LC_1RG---_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14723_04 : ~halts (TM_from_str "1RB0RD_0LC0RF_1LA1RD_0RE1LB_0RB0LC_1RG---_1LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14723_05 : ~halts (TM_from_str "1RB0RD_0LC0RF_1LA1RD_0RE1LB_0RB0LE_1RG---_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14723_06 : ~halts (TM_from_str "1RB0RD_0LC0RF_1LE0RD_0RB0LC_1RB1LG_1RC---_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14723_07 : ~halts (TM_from_str "1RB0RD_0LC0RF_1LE0RD_0RB0LD_1RB1LG_1RC---_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14723_08 : ~halts (TM_from_str "1RB0RD_0LC0RF_1LF0RD_0RE---_1RF1LC_0LG1RA_0LA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [1] [1;0] [1] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14723_09 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RA1LC_0RE1LB_0LB1LA_0RA1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14723_10 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RA1LC_1RE1LB_1LD0RF_0RA1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14723_11 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD0LD_0RE1LB_1LF1RC_0LC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14723_12 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD0LD_0RE1LB_1LF1RC_0RD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14723_13 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LC_1LE1RA_0LD0LB_0RB1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14723_14 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RE1LD_1LB0LF_0RD1LA_0RC0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LF_1LE1RD_1RB0RF_0LD1RA_0LC0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
