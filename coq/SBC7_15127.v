(* SBC7_15127.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15127) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15127_00 : ~halts (TM_from_str "1RB0RG_0RC0LG_1LC1LD_0RE0LE_1LF0LF_1LA1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RG_1RC1RD_0LE0RE_1RF0RF_1RA1RD_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15127_01 : ~halts (TM_from_str "1RB0RG_0RC0LG_1LD0LE_1LE0LE_1LA1LF_0RC0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RG_1RD0RE_1RE0RE_1RA1RF_0LC0RD_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15127_02 : ~halts (TM_from_str "1RB0RG_0RC0LG_1LD0LE_1LE0LE_1LA1LF_0RD0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RG_1RD0RE_1RE0RE_1RA1RF_0LD0RD_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15127_03 : ~halts (TM_from_str "1RB0RG_0RC0LG_1LD0RA_0LE1LD_0LF0LD_1RF1RB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15127_04 : ~halts (TM_from_str "1RB0RG_0RC0LG_1LD0RA_1LE---_1LF0RF_1LA0LG_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RG_1RD0LA_1RE---_1RF0LF_1RA0RG_0RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [1] [1;0;0] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15127_05 : ~halts (TM_from_str "1RB0RG_0RC0LG_1LD0RD_0LE0RD_1RB1LF_0LB0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RG_1RD0LD_0RE0LD_1LB1RF_0RB0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15127_06 : ~halts (TM_from_str "1RB0RG_0RC0LG_1LD0RD_0LE0RG_1RB1LF_0LB0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RG_1RD0LD_0RE0LG_1LB1RF_0RB0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15127_07 : ~halts (TM_from_str "1RB0RG_0RC0LG_1LD0RD_0LE1RF_1RB1LC_0LA0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RG_1RD0LD_0RE1LF_1LB1RC_0RA0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_15127_08 : ~halts (TM_from_str "1RB0RG_0RC0LG_1LD1LF_0LE0RA_1LB0LE_1RD---_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RG_1RD1RF_0RE0LA_1RB0RE_1LD---_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15127_09 : ~halts (TM_from_str "1RB0RG_0RC0LG_1LD1LF_1LE0LE_1LA1LF_0RD0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RG_1RD1RF_1RE0RE_1RA1RF_0LD0RD_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15127_10 : ~halts (TM_from_str "1RB0RG_0RC0LG_1LD1RA_1RE1RF_0RB1LF_---0LA_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_15127_11 : ~halts (TM_from_str "1RB0RG_0RC0LG_1LD1RE_0LE---_1RF0LB_0RA0RG_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_15127_12 : ~halts (TM_from_str "1RB0RG_0RC0LG_1LD1RE_0LE---_1RF0LB_0RA1RB_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B E [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15127_13 : ~halts (TM_from_str "1RB0RG_0RC0LG_1LD1RE_0LE---_1RF0LB_0RA1RD_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E D [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_15127_14 : ~halts (TM_from_str "1RB0RG_0RC0LG_1LD1RE_0LE---_1RF0LB_0RA1RG_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.
