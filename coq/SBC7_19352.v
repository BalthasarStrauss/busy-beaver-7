(* SBC7_19352.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19352) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19352_00 : ~halts (TM_from_str "1RB1LB_0LC0LG_1LF1LD_0RE1LB_0RC1RE_1LD---_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RG_1RF1RD_0LE1RB_0LC1LE_1RD---_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19352_01 : ~halts (TM_from_str "1RB1LB_0LC0LG_1LF1LD_0RE1LB_0RC1RE_1LD---_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RG_1RF1RD_0LE1RB_0LC1LE_1RD---_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19352_02 : ~halts (TM_from_str "1RB1LB_0LC0RA_---0RD_1RE0LF_1LD1RA_0LG0LD_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_---0LD_1LE0RF_1RD1LA_0RG0RD_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F D [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19352_03 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LE0RD_1LE0RA_0RF0LF_0LG1RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RE0LD_1RE0LA_0LF0RF_0RG1LD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19352_04 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_0RE---_1LB1LA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_0LE---_1RB1RA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19352_05 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_0RE---_1LB1LA_1LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_0LE---_1RB1RA_1RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19352_06 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_0RE0LC_1LB1LA_1LA1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_0LE0RC_1RB1RA_1RA1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19352_07 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_0RE1LB_1LB1LA_1LD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_0LE1RB_1RB1RA_1RD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19352_08 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_0RE1LC_1LC1LA_0LG---_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_0LE1RC_1RC1RA_0RG---_1RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F C [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19352_09 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_0RE1RE_1LB1LA_1LD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_0LE1LE_1RB1RA_1RD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19352_10 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE0RF_1LB0LD_1LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE0LF_1RB0RD_1RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19352_11 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE0RF_1LF0LD_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE0LF_1RF0RD_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19352_12 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE0RF_1LF0LD_1LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE0LF_1RF0RD_1RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19352_13 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE1LA_1LB1LC_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE1RA_1RB1RC_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19352_14 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE1LA_1LB1LC_1LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE1RA_1RB1RC_1RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.
