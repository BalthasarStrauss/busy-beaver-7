(* SBC7_13111.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13111) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13111_00 : ~halts (TM_from_str "1RB0LB_0LC1RE_1RE0LD_1LA0RE_1LF1LA_1LG0RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_1LE0RD_1RA0LE_1RF1RA_1RG0LD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13111_01 : ~halts (TM_from_str "1RB0LB_0LC1RF_0RD1RD_0RE---_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13111_02 : ~halts (TM_from_str "1RB0LB_0LC1RF_1RE1LD_1LB0RB_0RD1LG_0LD0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LF_1LE1RD_1RB0LB_0LD1RG_0RD0RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13111_03 : ~halts (TM_from_str "1RB0LB_0LC1RF_1RE1LD_1LB1LF_0RD---_0RG0LA_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LF_1LE1RD_1RB1RF_0LD---_0LG0RA_1LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13111_04 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RG0LD_0RE0RG_0LF0RD_1LA---_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LG0RD_0LE0LG_0RF0LD_1RA---_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13111_05 : ~halts (TM_from_str "1RB0LB_0RC---_1LD0RF_1LE1RF_0RF0LC_1RG0LA_1LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC---_1RD0LF_1RE1LF_0LF0RC_1LG0RA_1RG1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13111_06 : ~halts (TM_from_str "1RB0LB_0RC---_1LD1RE_0LE0LE_0RG1LF_0RA1RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13111_07 : ~halts (TM_from_str "1RB0LB_0RC---_1LD1RE_0LE0RG_0RF1LD_0LA0RB_1RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_13111_08 : ~halts (TM_from_str "1RB0LB_0RC0LA_1LD0RE_0LA0LE_1RF0LC_1RC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13111_09 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1LE_0LA0RB_0RF---_1LA1RG_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13111_10 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1LE_0LA0RE_0RF---_1RG0LE_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13111_11 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA---_1RF---_1RA1LG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13111_12 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0LC_1RF0RF_0RD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13111_13 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0LC_1RF1RA_0RD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13111_14 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RB_0RD0LF_1RG1RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
