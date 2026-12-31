(* SBC7_16770.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16770) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_16770_00 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD0RE_0LE0LD_1RF0LG_1RB---_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [1] [0;1;0] [1] [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16770_01 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD0RF_0LF1LE_1LA---_1RG0LC_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_16770_02 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD0RG_0LA0LE_0LF---_1RE1LG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB0LA_1RD0LG_0RA0RE_0RF---_1LE1RG_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E C [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_16770_03 : ~halts (TM_from_str "1RB1RC_1LB1LC_0LD0LD_1LE0RE_1RA0LF_1LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_0RD0RD_1RE0LE_1LA0RF_1RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_16770_04 : ~halts (TM_from_str "1RB1RC_1LB1LC_0LD0LD_1LE0RE_1RA0LF_1LD0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_0RD0RD_1RE0LE_1LA0RF_1RD0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_16770_05 : ~halts (TM_from_str "1RB1RC_1LB1LC_0LD0LD_1LE0RE_1RA0LF_1LD0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_0RD0RD_1RE0LE_1LA0RF_1RD0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_16770_06 : ~halts (TM_from_str "1RB1RC_1LB1LC_0LD0LD_1LE0RE_1RA0LF_1LD0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_0RD0RD_1RE0LE_1LA0RF_1RD0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_16770_07 : ~halts (TM_from_str "1RB1RC_1LB1LC_0LD0LD_1LE0RE_1RA0LF_1LD1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_0RD0RD_1RE0LE_1LA0RF_1RD1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16770_08 : ~halts (TM_from_str "1RB1RC_1LB1LC_0RD0LG_1RG0RE_0RA0LF_1LA---_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_16770_09 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LA0LD_1LE0RE_1RA0LF_1LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1RA0RD_1RE0LE_1LA0RF_1RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16770_10 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LD0LF_1LE0RE_0RA0LC_0RE1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1RD0RF_1RE0LE_0LA0RC_0LE1RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16770_11 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LD0RA_1LE1LF_0RF---_0LG0RC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1RD0LA_1RE1RF_0LF---_0RG0LC_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G A [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16770_12 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LD0RA_1LE1LF_0RF---_0LG0RC_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1RD0LA_1RE1RF_0LF---_0RG0LC_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G A [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_16770_13 : ~halts (TM_from_str "1RB1RC_1LB1LC_1RB0LD_1LE0RE_1RA0LF_1LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1LB0RD_1RE0LE_1LA0RF_1RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_16770_14 : ~halts (TM_from_str "1RB1RC_1LB1LC_1RB0LD_1LE0RE_1RA0LF_1LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1LB0RD_1RE0LE_1LA0RF_1RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.
