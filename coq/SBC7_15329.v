(* SBC7_15329.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15329) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15329_00 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_0RE---_1LB0RG_1LA0LC_0RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_0LE---_1RB0LG_1RA0RC_0LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15329_01 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_0RE---_1LB0RG_1LA0LG_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_0LE---_1RB0LG_1RA0RG_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15329_02 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE---_1LB0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE---_1RB0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15329_03 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE---_1LB0RG_1LA0LC_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE---_1RB0LG_1RA0RC_1LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15329_04 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE0LC_1LB0RA_1LA1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE0RC_1RB0LA_1RA1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15329_05 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE0LC_1LD0RA_1LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE0RC_1RD0LA_1RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15329_06 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE1LA_1LF1LC_1LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE1RA_1RF1RC_1RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15329_07 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE1LB_1LC0RA_1LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE1RB_1RC0LA_1RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15329_08 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE1LC_1LD0RA_1LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE1RC_1RD0LA_1RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15329_09 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE1LE_1LC0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE1RE_1RC0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15329_10 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LG0RD_1RE---_1LF0RA_0LG1LC_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RG0LD_1LE---_1RF0LA_0RG1RC_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15329_11 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LG0RD_1RE---_1LF0RA_0RB1LC_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RG0LD_1LE---_1RF0LA_0LB1RC_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15329_12 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LG0RD_1RE0LF_1LD0RA_0RB---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RG0LD_1LE0RF_1RD0LA_0LB---_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15329_13 : ~halts (TM_from_str "1RB1LB_0LC0RA_1RB0RD_1RE0LB_1LF0RA_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_1LB0LD_1LE0RB_1RF0LA_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15329_14 : ~halts (TM_from_str "1RB1LB_0LC0RB_1RE1LD_0LE1LG_0RF0LB_1LB0RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LB_1LE1RD_0RE1RG_0LF0RB_1RB0LB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
