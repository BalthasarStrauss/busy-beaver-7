(* SBC7_13210.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13210) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13210_00 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1LF_0RF---_1LA0RB_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13210_01 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RF_1RE0RB_0LE1LA_0RD0LA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13210_02 : ~halts (TM_from_str "1RB0LA_1LB0RC_1RE0LD_1LA---_1RF0RG_1LA0RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13210_03 : ~halts (TM_from_str "1RB0LA_1LB1RC_1LA0RD_1LC1RE_1RG0RF_0LE0RC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13210_04 : ~halts (TM_from_str "1RB0LA_1LC---_1RF1LD_0LE0LG_1RC1RC_1LA0RE_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_1LF1RD_0RE0RG_1LC1LC_1RA0LE_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A G [1] [0] [1;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13210_05 : ~halts (TM_from_str "1RB0LA_1LC---_1RF1LD_0RE1RA_0LC0RF_0RG0LF_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_13210_06 : ~halts (TM_from_str "1RB0LA_1LC0LB_0LF1RD_1LB0RE_1LC0RA_1RE0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RB_0RF1LD_1RB0LE_1RC0LA_1LE0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C D [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13210_07 : ~halts (TM_from_str "1RB0LA_1LC0LC_1RD0LB_0LA0RE_1RF0LC_0RD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13210_08 : ~halts (TM_from_str "1RB0LA_1LC0LF_0RA0LD_1LE0RG_1LF0LG_1LG1RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RF_0LA0RD_1RE0LG_1RF0RG_1RG1LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13210_09 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RA0LD_1LE0LG_1RB0LF_0LC1RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LA0RD_1RE0RG_1LB0RF_0RC1LB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13210_10 : ~halts (TM_from_str "1RB0LA_1LC0RA_1RE0LD_1LE0LG_0LB0LF_0LC1RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_1LE0RD_1RE0RG_0RB0RF_0RC1LA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13210_11 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RB0LD_0RE0LA_1LA0RG_0LA1RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13210_12 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RG0RD_0RB0LE_1LA0RD_1RE---_1RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13210_13 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LA0RD_1RF0LE_1LA0RF_1RC1LG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_13210_14 : ~halts (TM_from_str "1RB0LA_1LC1LE_---1LD_1LA1LF_1RG1RF_1LD0LB_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RE_---1RD_1RA1RF_1LG1LF_1RD0RB_1LD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F D [0] [1] [1;0;1] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.
