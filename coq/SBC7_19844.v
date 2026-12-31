(* SBC7_19844.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19844) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19844_00 : ~halts (TM_from_str "1RB1LF_0LC0LG_0LA1RD_0RE0LB_1LB0RF_1LG0RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_0RA1LD_0LE0RB_1RB0LF_1RG0LC_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19844_01 : ~halts (TM_from_str "1RB1LF_0LC0LG_0LA1RD_0RE0LB_1LC0RC_1LC0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_0RA1LD_0LE0RB_1RC0LC_1RC0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19844_02 : ~halts (TM_from_str "1RB1LF_0LC0LG_0LA1RD_0RE1LG_1LC0RC_0LD0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_0RA1LD_0LE1RG_1RC0LC_0RD0LC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19844_03 : ~halts (TM_from_str "1RB1LF_0LC0LG_0LA1RD_0RE1LG_1LC0RC_0LD0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_0RA1LD_0LE1RG_1RC0LC_0RD0LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_19844_04 : ~halts (TM_from_str "1RB1LF_0LC0LG_1LD0RD_1RE0LA_1RC0RA_1LG---_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_1RD0LD_1LE0RA_1LC0LA_1RG---_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F G [1] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_19844_05 : ~halts (TM_from_str "1RB1LF_0LC0LG_1LD0RD_1RE0LA_1RC1LG_1LG---_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_1RD0LD_1LE0RA_1LC1RG_1RG---_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F G [1] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19844_06 : ~halts (TM_from_str "1RB1LF_0LC0RA_1RE0LD_1RC---_1LA0LF_0RE1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LA_1LE0RD_1LC---_1RA0RF_0LE1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19844_07 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RC1RD_1RE0RC_1LA0LC_0LG0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LB_0LC1LD_1LE0LC_1RA0RC_0RG0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19844_08 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RB0RD_1RE---_1LA1RG_1RA0LE_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19844_09 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RF1LD_1RC1LE_1LA1LB_0RG---_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LB_1LF1RD_1LC1RE_1RA1RB_0LG---_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19844_10 : ~halts (TM_from_str "1RB1LF_0LC0RC_0LA1RD_0RE0LG_1LC0RC_0LD0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LC_0RA1LD_0LE0RG_1RC0LC_0RD0LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19844_11 : ~halts (TM_from_str "1RB1LF_0LC0RC_0LA1RD_0RE0LG_1LC0RC_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LC_0RA1LD_0LE0RG_1RC0LC_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19844_12 : ~halts (TM_from_str "1RB1LF_0LC0RC_1LG1RD_1RE0RC_1LA0LC_0LE0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LC_1RG1LD_1LE0LC_1RA0RC_0RE0RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19844_13 : ~halts (TM_from_str "1RB1LF_0LC0RC_1LG1RD_1RE0RC_1LA0LC_0LE0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LC_1RG1LD_1LE0LC_1RA0RC_0RE0RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19844_14 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA1LD_0RE1LB_1LB0RB_0LG---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA1RD_0LE1RB_1RB0LB_0RG---_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
