(* SBC7_18778.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18778) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18778_00 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LD1RG_0LE---_0RF0LB_0LA0RB_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18778_01 : ~halts (TM_from_str "1RB0LG_0RC1RE_0RD0RB_1LE1RA_0LF---_0LA0RC_0LB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_18778_02 : ~halts (TM_from_str "1RB0LG_0RC1RE_0RD0RB_1LE1RA_0LF---_0LA0RG_0LB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A B [0] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18778_03 : ~halts (TM_from_str "1RB0LG_0RC1RE_1LD---_0LE0RE_1RD1RF_0RA0LD_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18778_04 : ~halts (TM_from_str "1RB0LG_0RC1RE_1LD---_0LE1RF_1RF0RD_0RA0RE_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18778_05 : ~halts (TM_from_str "1RB0LG_0RC1RE_1RD0LF_0LB0RD_1LC1LA_1LE0RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LE_1LD0RF_0RB0LD_1RC1RA_1RE0LC_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18778_06 : ~halts (TM_from_str "1RB0LG_0RC1RF_0LD---_1LE1RD_1RB0LD_1RG1RA_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18778_07 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD0RB_0LE1LF_1LD0LA_0RB0LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18778_08 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD0RB_0LE1LF_1LD0LA_0RB0LA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18778_09 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD0RB_0LE1LF_1LD0LA_0RB1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18778_10 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD0RB_0LE1LF_1LD0LA_0RB1RD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18778_11 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD0RB_0LE1RF_1LD0LA_0RB0LA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18778_12 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD0RB_0LE1RF_1LD0LA_0RB1RD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18778_13 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD0RB_1LE1RA_0LF---_0LA0LB_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18778_14 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0RD_0LE0LF_1RB1LC_0RA1LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0LD_0RE0RF_1LB1RC_0LA1RA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
