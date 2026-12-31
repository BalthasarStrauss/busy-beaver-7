(* SBC7_17956.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17956) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17956_00 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LG_0RE0LB_0RF1LD_1LB1RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD1RG_0LE0RB_0LF1RD_1RB1LF_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17956_01 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD1LG_1RE0LB_1LB1RE_0RE1LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LF_0RD1RG_1LE0RB_1RB1LE_0LE1RD_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17956_02 : ~halts (TM_from_str "1RB0LC_1LB0RA_0LD0LG_1RE1LF_0RF0LA_1LC0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LA_0RD0RG_1LE1RF_0LF0RA_1RC0LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17956_03 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LE0LD_0RE---_1RF1LG_0RG0LA_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_0RE0RD_0LE---_1LF1RG_0LG0RA_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17956_04 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LF1RD_0RE0LA_1LC1LG_1RD1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_0RF1LD_0LE0RA_1RC1RG_1LD1RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17956_05 : ~halts (TM_from_str "1RB0LC_1LB0RC_1LF0RD_0RE1LG_0LF1LA_1LA0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_1RF0LD_0LE1RG_0RF1RA_1RA0RD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17956_06 : ~halts (TM_from_str "1RB0LC_1LB1LC_0LD0LG_1RE1LF_0RF0LA_1LC0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RC_0RD0RG_1LE1RF_0LF0RA_1RC0LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17956_07 : ~halts (TM_from_str "1RB0LC_1LB1RA_0LE0LD_0RE---_1RF1LG_0RG0LA_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1LA_0RE0RD_0LE---_1LF1RG_0LG0RA_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17956_08 : ~halts (TM_from_str "1RB0LC_1LC---_0LE0LD_0RE---_1RF1LG_0RG0LA_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_0RE0RD_0LE---_1LF1RG_0LG0RA_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17956_09 : ~halts (TM_from_str "1RB0LC_1LC0LA_0LG1RD_---0RE_1LF0RF_0LG1RB_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RA_0RG1LD_---0LE_1RF0LF_0RG1LB_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17956_10 : ~halts (TM_from_str "1RB0LC_1LC0LF_0LE1RD_0RB0LA_1RD1LB_0RG---_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RF_0RE1LD_0LB0RA_1LD1RB_0LG---_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17956_11 : ~halts (TM_from_str "1RB0LC_1LC0LG_0LE1RD_0RB0LA_1LF1LB_0RC1RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RG_0RE1LD_0LB0RA_1RF1RB_0LC1LC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17956_12 : ~halts (TM_from_str "1RB0LC_1LC0LG_0RA0LD_1LE---_1RF0LF_0LC0RB_1RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RG_0LA0RD_1RE---_1LF0RF_0RC0LB_1LD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17956_13 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RF1LD_1LE0LG_0LB0LD_1LA0LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LF1RD_1RE0RG_0RB0RD_1RA0RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17956_14 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RF1LD_1LE0LG_0LB0LD_1LA1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LF1RD_1RE0RG_0RB0RD_1RA1RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
