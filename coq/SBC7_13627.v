(* SBC7_13627.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13627) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13627_00 : ~halts (TM_from_str "1RB0LD_0LC1LF_1LD0RC_0LE---_1RA1LG_0LE0RF_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RF_1RD0LC_0RE---_1LA1RG_0RE0LF_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13627_01 : ~halts (TM_from_str "1RB0LD_0LC1LF_1LD0RC_0LE---_1RA1LG_0LE0RF_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RF_1RD0LC_0RE---_1LA1RG_0RE0LF_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13627_02 : ~halts (TM_from_str "1RB0LD_0LC1LF_1LD0RC_0LE---_1RA1LG_0LE0RF_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RF_1RD0LC_0RE---_1LA1RG_0RE0LF_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13627_03 : ~halts (TM_from_str "1RB0LD_0LC1LF_1LD0RC_0LE1LG_1RA1LF_0LA0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RF_1RD0LC_0RE1RG_1LA1RF_0RA0LD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13627_04 : ~halts (TM_from_str "1RB0LD_0LC1LF_1RB1RD_0RE1RF_1LF1RC_0LA0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13627_05 : ~halts (TM_from_str "1RB0LD_0LC1LF_1RD0RB_0RE1RF_1LF1RA_0LA0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13627_06 : ~halts (TM_from_str "1RB0LD_0LC1LG_---1RD_0RE1RG_1LF1RA_0RB0RD_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13627_07 : ~halts (TM_from_str "1RB0LD_0LC1LG_0RF0LD_0LE0RE_1RC1LB_1LD1LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RG_0LF0RD_0RE0LE_1LC1RB_1RD1RE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13627_08 : ~halts (TM_from_str "1RB0LD_0LC1LG_0RF0LD_0LE0RE_1RC1LB_1LD1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RG_0LF0RD_0RE0LE_1LC1RB_1RD1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13627_09 : ~halts (TM_from_str "1RB0LD_0LC1LG_1LD0RD_0LE1RF_1RF1LC_0RC0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RG_1RD0LD_0RE1LF_1LF1RC_0LC0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13627_10 : ~halts (TM_from_str "1RB0LD_0LC1LG_1RB1RD_0RE1RF_1LF1RC_0LA---_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13627_11 : ~halts (TM_from_str "1RB0LD_0LC1LG_1RE1LD_1LB0RF_0RD1LA_0LC1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RG_1LE1RD_1RB0LF_0LD1RA_0RC1LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13627_12 : ~halts (TM_from_str "1RB0LD_0LC1RA_0LA1RD_0RE1RC_1LC1RF_0RG---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13627_13 : ~halts (TM_from_str "1RB0LD_0LC1RA_0RG1RD_0RE1RF_1LF1RC_0LA---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13627_14 : ~halts (TM_from_str "1RB0LD_0LC1RB_1LF1RD_0LE0LG_1RF1LC_0RA1LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LB_1RF1LD_0RE0RG_1LF1RC_0LA1RD_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
