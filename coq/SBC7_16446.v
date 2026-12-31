(* SBC7_16446.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16446) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_16446_00 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LG0LD_1LA0LD_0RA0RF_0LE0LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0RG0RD_1RA0RD_0LA0LF_0RE0RB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_16446_01 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RA0LD_1LA0LC_0RA0RA_0LE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0LA0RD_1RA0RC_0LA0LA_0RE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_16446_02 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RA0LD_1LA0LC_0RA0RA_0LE1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0LA0RD_1RA0RC_0LA0LA_0RE1RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_16446_03 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RA0LD_1LA0LG_0RA0RC_0LE0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0LA0RD_1RA0RG_0LA0LC_0RE0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F D [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16446_04 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RA0LD_1LA1RC_0RA1RG_0LC0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0LA0RD_1RA1LC_0LA1LG_0RC0RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_16446_05 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RC0LD_1LA0LG_1LB0RA_0LE0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0LC0RD_1RA0RG_1RB0LA_0RE0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F D [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_16446_06 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RC0LD_1LA0LG_1LB0RA_0LE0LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0LC0RD_1RA0RG_1RB0LA_0RE0RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_16446_07 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RC0LD_1LA1LC_1LB0RA_0LE1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0LC0RD_1RA1RC_1RB0LA_0RE1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_16446_08 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LA0LD_1LA0LG_1LB0RA_0LE0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RA0RD_1RA0RG_1RB0LA_0RE0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F D [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16446_09 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LA1LD_0RD0LC_1LB0RA_0LE0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RA1RD_0LD0RC_1RB0LA_0RE0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16446_10 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LA1LD_0RD0LC_1LB0RA_0LE1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RA1RD_0LD0RC_1RB0LA_0RE1RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16446_11 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD0LB_1LA---_0LA1RA_0LG0RE_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RD0RB_1RA---_0RA1LA_0RG0LE_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B G A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_16446_12 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD0LC_0LE1LE_0RA0LB_0LG---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RD0RC_0RE1RE_0LA0RB_0RG---_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16446_13 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD0LC_0LE1LG_0RA0RF_0LE---_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RD0RC_0RE1RG_0LA0LF_0RE---_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_16446_14 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD0LC_1LA0LB_1LD0RA_0RE0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1RD0RC_1RA0RB_1RD0LA_0LE0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.
