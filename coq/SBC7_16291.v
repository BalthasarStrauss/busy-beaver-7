(* SBC7_16291.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16291) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_16291_00 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RA1RG_0LF0LB_0LA0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LA1LG_0RF0RB_0RA0LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A C [1] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16291_01 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RA1RG_0LF0LB_1LA0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LA1LG_0RF0RB_1RA0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_16291_02 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RA1RG_0LF0LB_1RF0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LA1LG_0RF0RB_1LF0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E C [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16291_03 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LD0LF_0LG---_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RD0RF_0RG---_1LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16291_04 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LD0LF_1LG---_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RD0RF_1RG---_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16291_05 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LF0LB_0LG0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RF0RB_0RG0LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16291_06 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LF0LB_0LG0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RF0RB_0RG0LA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16291_07 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LF0LG_0LC0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RF0RG_0RC0LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_16291_08 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0RF0LG_0LD1LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0LF0RG_0RD1RF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16291_09 : ~halts (TM_from_str "1RB1LE_1LC1RE_0LA1RD_0RB0LC_0LD1LF_1LG0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LE_0RA1LD_0LB0RC_0RD1RF_1RG0LF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16291_10 : ~halts (TM_from_str "1RB1LE_1LC1RE_1LE0LD_0LC---_0LF1LG_0RA0RF_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LE_1RE0RD_0RC---_0RF1RG_0LA0LF_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16291_11 : ~halts (TM_from_str "1RB1LE_1LC1RE_1RA1LD_0RB---_0RG0LF_1RD1LC_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16291_12 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LA1RD_---0RB_0LA0RG_0RE1RC_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16291_13 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LA1RD_1LD0RB_0LF0LG_0RB0LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_0RA1LD_1RD0LB_0RF0RG_0LB0RC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16291_14 : ~halts (TM_from_str "1RB1LE_1LC1RF_0LA1RD_1LD0RB_0LF1LG_0RB0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_0RA1LD_1RD0LB_0RF1RG_0LB0RC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
