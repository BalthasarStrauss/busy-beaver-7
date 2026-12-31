(* SBC7_16375.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16375) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16375_00 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RF_1LE1RG_1LC0RA_0LF1LE_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_16375_01 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RG_0LE0RA_1RF1LF_1RC1LE_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D C [1] [1] [1;0;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_16375_02 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RG_1LE1LC_0LA0RF_0LE1RE_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D C [0] [1] [1;0;0] [1] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_16375_03 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RG_1RE1RA_0LA0LG_1RG0LE_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16375_04 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RG_1RE0LA_0LA0RB_0LG0LB_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16375_05 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RG_1RE0LA_0LA0RB_0LG0LB_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16375_06 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RG_1RE0LG_0LA0RB_0LG0LB_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16375_07 : ~halts (TM_from_str "1RB1LF_0RC0LA_0LD0RC_0RE1RF_1RC1LA_1LE0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RA_0RD0LC_0LE1LF_1LC1RA_1RE0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16375_08 : ~halts (TM_from_str "1RB1LF_0RC0LA_0LD0RG_1RE0LG_1LB---_0LD1LE_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RA_0RD0LG_1LE0RG_1RB---_0RD1RE_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16375_09 : ~halts (TM_from_str "1RB1LF_0RC0LA_0LD1RE_1LB0LA_0RF0RG_1LC0RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RA_0RD1LE_1RB0RA_0LF0LG_1RC0LC_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_16375_10 : ~halts (TM_from_str "1RB1LF_0RC0LA_0RD0RF_1LE1RG_0RA0LE_0LG---_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16375_11 : ~halts (TM_from_str "1RB1LF_0RC0LA_1LD0RD_0LE1RB_1RB1LC_0RF0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RA_1RD0LD_0RE1LB_1LB1RC_0LF0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16375_12 : ~halts (TM_from_str "1RB1LF_0RC0LA_1LD0RD_0LE1RB_1RB1LC_0RG---_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RA_1RD0LD_0RE1LB_1LB1RC_0LG---_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16375_13 : ~halts (TM_from_str "1RB1LF_0RC0LA_1LD0RD_0LE1RB_1RB1LC_0RG---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RA_1RD0LD_0RE1LB_1LB1RC_0LG---_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16375_14 : ~halts (TM_from_str "1RB1LF_0RC0LA_1LD0RD_0LE1RB_1RB1LC_1RF0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RA_1RD0LD_0RE1LB_1LB1RC_1LF0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
