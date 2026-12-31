(* SBC7_13407.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13407) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13407_00 : ~halts (TM_from_str "1RB0LC_0LC1LA_0LF0RD_1RE0LC_1LF1RB_1RB0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RA_0RF0LD_1LE0RC_1RF1LB_1LB0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13407_01 : ~halts (TM_from_str "1RB0LC_0LC1LA_0LF0RD_1RE1RB_1LF1RB_0RD0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RA_0RF0LD_1LE1LB_1RF1LB_0LD0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13407_02 : ~halts (TM_from_str "1RB0LC_0LC1LA_0LF0RD_1RE1RB_1LF1RB_1RB0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RA_0RF0LD_1LE1LB_1RF1LB_1LB0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13407_03 : ~halts (TM_from_str "1RB0LC_0LC1LA_1LD0RD_1RE0LF_1LA1RB_0LA1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RA_1RD0LD_1LE0RF_1RA1LB_0RA1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13407_04 : ~halts (TM_from_str "1RB0LC_0LC1LA_1LD0RD_1RE0LF_1LE1RB_0LA1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RA_1RD0LD_1LE0RF_1RE1LB_0RA1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13407_05 : ~halts (TM_from_str "1RB0LC_0LC1LA_1LD0RD_1RE0LF_1LF1RB_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RA_1RD0LD_1LE0RF_1RF1LB_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13407_06 : ~halts (TM_from_str "1RB0LC_0LC1LA_1LD0RD_1RE0LF_1LF1RB_0LA1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RA_1RD0LD_1LE0RF_1RF1LB_0RA1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13407_07 : ~halts (TM_from_str "1RB0LC_0LC1LA_1RD0LD_0RE0LF_1LA1RC_0RE0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13407_08 : ~halts (TM_from_str "1RB0LC_0LC1LB_1LF0LD_1LE0RG_1RF1LB_1RD1RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RB_1RF0RD_1RE0LG_1LF1RB_1LD1LA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C E [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13407_09 : ~halts (TM_from_str "1RB0LC_0LC1LC_---1LD_0LE0LA_1LF0RG_0RG1LA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RC_---1RD_0RE0RA_1RF0LG_0LG1RA_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13407_10 : ~halts (TM_from_str "1RB0LC_0LC1LC_---1LD_0LE0LA_1LF0RG_1RE1LA_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RC_---1RD_0RE0RA_1RF0LG_1LE1RA_1LE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13407_11 : ~halts (TM_from_str "1RB0LC_0LC1LC_---1LD_0LE0LA_1LF0RG_1RE1LA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RC_---1RD_0RE0RA_1RF0LG_1LE1RA_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13407_12 : ~halts (TM_from_str "1RB0LC_0LC1LC_1LA0LD_0RE0RG_1RF0RA_0RB1RD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13407_13 : ~halts (TM_from_str "1RB0LC_0LC1LD_1LF0RD_0RE---_1LB0RB_1RC0LG_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RD_1RF0LD_0LE---_1RB0LB_1LC0RG_0RA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13407_14 : ~halts (TM_from_str "1RB0LC_0LC1LE_0LF0RD_1LE---_0LF0RE_1RA1LG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RE_0RF0LD_1RE---_0RF0LE_1LA1RG_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
