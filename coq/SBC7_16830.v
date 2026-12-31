(* SBC7_16830.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16830) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16830_00 : ~halts (TM_from_str "1RB1RD_0RC0LG_0RD0RB_1LE1RA_0LF0RB_0LA1LD_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16830_01 : ~halts (TM_from_str "1RB1RD_0RC0LG_0RD0RB_1LE1RA_0LF0RB_0LA1LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16830_02 : ~halts (TM_from_str "1RB1RD_0RC0LG_0RD0RB_1LE1RA_0LF0RB_0LA1RF_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16830_03 : ~halts (TM_from_str "1RB1RD_0RC0LG_0RD0RB_1LE1RA_0LF0RB_0LA1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16830_04 : ~halts (TM_from_str "1RB1RD_0RC0LG_0RD0RB_1LE1RA_0LF1RB_0LA0RE_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16830_05 : ~halts (TM_from_str "1RB1RD_0RC0LG_0RD0RB_1LE1RA_0LF1RB_0LA1LD_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16830_06 : ~halts (TM_from_str "1RB1RD_0RC0LG_0RD0RB_1LE1RA_0LF1RB_0LA1LE_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16830_07 : ~halts (TM_from_str "1RB1RD_0RC0LG_0RD0RB_1LE1RA_0LF1RB_0LA1RD_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16830_08 : ~halts (TM_from_str "1RB1RD_0RC0LG_0RD0RB_1LE1RA_0LF1RB_1RE0LA_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16830_09 : ~halts (TM_from_str "1RB1RD_0RC0LG_0RD0RB_1LE1RA_1LF0RF_1RB0LD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_16830_10 : ~halts (TM_from_str "1RB1RD_0RC0LG_0RD0RF_1LE1RA_0LF1LC_0LA0RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16830_11 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD0RA_0LE---_1LG0LF_1LD0RC_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16830_12 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD0RA_0LE---_1LG0LF_1LD0RF_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16830_13 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD0RD_0LE1LB_0RG1LF_0LB0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RG_1RD0LD_0RE1RB_0LG1RF_0RB0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16830_14 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD0RD_0LE1LB_0RG1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RG_1RD0LD_0RE1RB_0LG1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
