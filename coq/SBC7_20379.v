(* SBC7_20379.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20379) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20379_00 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LB0LD_1LE0LD_1RF1LC_1RA0RF_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20379_01 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LB0LD_1LE0LD_1RF1LC_1RA0RF_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20379_02 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD0RA_1LE---_0LF0LB_1RB0LC_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD0LA_1RE---_0RF0RB_1LB0RC_1LE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [1;0;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20379_03 : ~halts (TM_from_str "1RB1RG_0RC1RG_0LD0RF_1LE1RD_0RD0LF_1RA0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [0] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20379_04 : ~halts (TM_from_str "1RB1RG_0RC1RG_1RD0LA_1LE0RB_1LC1LF_1RC0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_20379_05 : ~halts (TM_from_str "1RB1RG_1LB0LC_0LD1LF_1RD1RE_1RA0RD_0LC0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F E G [1] [1] [0;1;0;1] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_20379_06 : ~halts (TM_from_str "1RB1RG_1LB0LC_0RD1LG_0LE---_0LF0LC_1RA1LD_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RB0RC_0LD1RG_0RE---_0RF0RC_1LA1RD_0LA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [0] [1;0] [0] [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_20379_07 : ~halts (TM_from_str "1RB1RG_1LB0LC_0RD1LG_0LE---_0LF0LE_1RA1LD_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RB0RC_0LD1RG_0RE---_0RF0RE_1LA1RD_0LA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [1] [1] [0;1] [1] [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20379_08 : ~halts (TM_from_str "1RB1RG_1LB0LC_1RD0LF_0RE0RG_0LA1RC_0RE0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_20379_09 : ~halts (TM_from_str "1RB1RG_1LB1LC_0LD---_1LE0LC_1LF0LA_0RA0RG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RB1RC_0RD---_1RE0RC_1RF0RA_0LA0LG_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_20379_10 : ~halts (TM_from_str "1RB1RG_1LB1LC_0LD---_1LE0LG_1LF0LA_0RA0RG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RB1RC_0RD---_1RE0RG_1RF0RA_0LA0LG_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20379_11 : ~halts (TM_from_str "1RB1RG_1LB1LC_0LD1LF_0LE1LD_1RF1RB_1RG---_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RB1RC_0RD1RF_0RE1RD_1LF1LB_1LG---_1LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E D [0] [0] [1;0] [0] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_20379_12 : ~halts (TM_from_str "1RB1RG_1LB1LC_0LD1LF_1LE0LC_1LF0LA_0RA0RC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RB1RC_0RD1RF_1RE0RC_1RF0RA_0LA0LC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20379_13 : ~halts (TM_from_str "1RB1RG_1LB1RC_---0LD_0LD1LE_1LF0LB_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_20379_14 : ~halts (TM_from_str "1RB1RG_1LC---_0LD1LC_1LE0LC_1LF0LA_0RA0RG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_0RD1RC_1RE0RC_1RF0RA_0LA0LG_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.
