(* SBC7_14316.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14316) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14316_00 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_0RE0RB_1RF---_1LG0RB_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_0LE0LB_1LF---_1RG0LB_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14316_01 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_0RE1LA_1RF---_1LG1LD_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_0LE1RA_1LF---_1RG1RD_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14316_02 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_0RE1LG_1RF---_1LG1LA_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_0LE1RG_1LF---_1RG1RA_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14316_03 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE0LG_0RF---_1LB1LA_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE0RG_0LF---_1RB1RA_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_14316_04 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE0LG_0RF---_1LB1LF_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE0RG_0LF---_1RB1RF_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A C [0] [1] [1;1;0] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14316_05 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE0RA_0RF---_1LB0LG_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE0LA_0LF---_1RB0RG_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14316_06 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE0RA_1RF---_1LC0RD_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE0LA_1LF---_1RC0LD_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14316_07 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE0RA_1RF---_1LC0RD_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE0LA_1LF---_1RC0LD_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14316_08 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE1LA_0RF---_1LB1LF_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE1RA_0LF---_1RB1RF_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14316_09 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE1LE_1RF---_1LC0RD_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE1RE_1LF---_1RC0LD_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14316_10 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0RB_0RE1LA_1LF1RF_1LC---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0LB_0LE1RA_1RF1LF_1RC---_1RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14316_11 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA1RD_0LE1LB_0LA0RF_1RC0LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA1LD_0RE1RB_0RA0LF_1LC0RE_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14316_12 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LD0LB_0RE0LE_0RF1LA_1LG1LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RD0RB_0LE0RE_0LF1RA_1RG1RA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14316_13 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LD0LB_0RE0LE_0RF1LA_1LG1LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RD0RB_0LE0RE_0LF1RA_1RG1RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B E [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14316_14 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LD0LB_0RE0LE_1RF1LA_1LC0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RD0RB_0LE0RE_1LF1RA_1RC0LD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
