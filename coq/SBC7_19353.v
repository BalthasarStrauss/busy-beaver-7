(* SBC7_19353.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19353) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19353_00 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE1LA_1LE1LC_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE1RA_1RE1RC_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19353_01 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE1LA_1LE1LC_1LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE1RA_1RE1RC_1RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19353_02 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE1RB_1LB1LD_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE1LB_1RB1RD_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19353_03 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE1RB_1LB1LD_1LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE1LB_1RB1RD_1RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19353_04 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE1RB_1LF1LD_1LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE1LB_1RF1RD_1RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19353_05 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LG1LD_0RD0RE_1RF---_1LB0RA_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RG1RD_0LD0LE_1LF---_1RB0LA_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19353_06 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LG1LD_0RD0RE_1RF---_1LF0RA_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RG1RD_0LD0LE_1LF---_1RF0LA_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19353_07 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LG1LD_0RD0RE_1RF---_1LG0RA_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RG1RD_0LD0LE_1LF---_1RG0LA_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19353_08 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LG1LD_0RE---_0RF0RE_1LB1LA_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RG1RD_0LE---_0LF0LE_1RB1RA_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19353_09 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LG1LD_0RE---_1RF0RE_1LB0RA_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RG1RD_0LE---_1LF0LE_1RB0LA_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19353_10 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LG1LD_0RE---_1RF0RE_1LF0RA_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RG1RD_0LE---_1LF0LE_1RF0LA_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19353_11 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LG1LD_0RE---_1RF0RE_1LG0RA_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RG1RD_0LE---_1LF0LE_1RG0LA_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19353_12 : ~halts (TM_from_str "1RB1LB_0LC0RA_0RA0RD_1RE0LD_1LF1LB_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0LA0LD_1LE0RD_1RF1RB_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F G [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19353_13 : ~halts (TM_from_str "1RB1LB_0LC0RB_1LF1LD_1LE---_1LA0LB_0RG0RB_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LB_1RF1RD_1RE---_1RA0RB_0LG0LB_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19353_14 : ~halts (TM_from_str "1RB1LB_0LC0RB_1LF1LD_1LE---_1LA0LB_0RG1RA_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LB_1RF1RD_1RE---_1RA0RB_0LG1LA_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
