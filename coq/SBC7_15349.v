(* SBC7_15349.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15349) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15349_00 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD0RE_0LA0RG_1LF---_0LD0RC_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15349_01 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD0RE_0LA0RG_1LF---_1LA0RC_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15349_02 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD0RE_0LC0RG_1LF---_1LA0RC_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=100101 d1=110101 d1a=11 *)
Lemma sbc7_15349_03 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD1LE_1LC0LF_1LD---_1LB1RA_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_1LD1RE_1RC0RF_1RD---_1RB1LA_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [1;0;0;1;0;1] [1;1;0;1;0;1] [1;0;1;0;1;0] [1;1] [0;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=100101 d1=110101 d1a=11 *)
Lemma sbc7_15349_04 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD1LE_1LC0LF_1LD---_1RG1RA_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_1LD1RE_1RC0RF_1RD---_1LG1LA_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [1;0;0;1;0;1] [1;1;0;1;0;1] [1;0;1;0;1;0] [1;1] [0;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15349_05 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD0LG_0LE0LD_0LF0RD_1RA1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD0RG_0RE0RD_0RF0LD_1LA1RC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15349_06 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD0LG_0LE0LD_1RD0LF_1RA1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD0RG_0RE0RD_1LD0RF_1LA1RC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15349_07 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD0RA_0LE0LG_1RB0LF_1LC1LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD0LA_0RE0RG_1LB0RF_1RC1RE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15349_08 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD1RA_0LE0LD_0LA0LF_1LG1LC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD1LA_0RE0RD_0RA0RF_1RG1RC_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15349_09 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD1RA_0LE0LD_1RB0LF_1LG1LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD1LA_0RE0RD_1LB0RF_1RG1RC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15349_10 : ~halts (TM_from_str "1RB1LB_0RC0RB_1LD1RG_0LE0RA_1LA1LF_0LG---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LB_1RD1LG_0RE0LA_1RA1RF_0RG---_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15349_11 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD0LG_0LE0LD_0LF0RD_1RA1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD0RG_0RE0RD_0RF0LD_1LA1RC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_15349_12 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD0RA_1LE0LG_0LA0LF_1LC1LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD0LA_1RE0RG_0RA0RF_1RC1RE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_15349_13 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD0RA_1LE0LG_0LA0LF_1LC1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD0LA_1RE0RG_0RA0RF_1RC1LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F G [1] [0] [0;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15349_14 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_0LE0LD_1RB0LF_1LG1LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_0RE0RD_1LB0RF_1RG1RC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.
