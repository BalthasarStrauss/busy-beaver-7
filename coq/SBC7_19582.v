(* SBC7_19582.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19582) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19582_00 : ~halts (TM_from_str "1RB1LD_0RC1RD_1LD1RE_0LA0LG_1RF0LA_1RC0RB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19582_01 : ~halts (TM_from_str "1RB1LD_0RC1RD_1LD1RE_0LA0LG_1RF0LB_1RC0RB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19582_02 : ~halts (TM_from_str "1RB1LD_0RC1RD_1LD1RE_0LA0RE_0RF0RG_0LA0RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_19582_03 : ~halts (TM_from_str "1RB1LD_0RC1RE_0RD1LG_1LE0RF_0LF0LE_0LA1RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_0LD1RG_1RE0LF_0RF0RE_0RA1LB_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D G [0] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19582_04 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD0LE_0LE---_0RA1LF_1LG0LA_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD0RE_0RE---_0LA1RF_1RG0RA_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19582_05 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD0LE_0LE---_0RA1LF_1LG0LA_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD0RE_0RE---_0LA1RF_1RG0RA_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19582_06 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD0LE_0LE---_0RA1LF_1LG0LA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD0RE_0RE---_0LA1RF_1RG0RA_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19582_07 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD0LE_0LE---_0RA1LF_1LG0LA_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD0RE_0RE---_0LA1RF_1RG0RA_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19582_08 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD0LE_0LE---_0RA1LF_1LG0LA_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD0RE_0RE---_0LA1RF_1RG0RA_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19582_09 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD0LE_0LE---_0RA1LF_1LG0LA_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD0RE_0RE---_0LA1RF_1RG0RA_1RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19582_10 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD0LE_0LE---_0RA1LF_1LG0LA_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD0RE_0RE---_0LA1RF_1RG0RA_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_19582_11 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD0LG_0LE---_0RA1LF_1LG0LA_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD0RG_0RE---_0LA1RF_1RG0RA_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F B [1] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_19582_12 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD0RG_0LE0RF_1LF0LE_0LA1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD0LG_0RE0LF_1RF0RE_0RA1LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G F E [0] [1] [0;1;0] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19582_13 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RA_0LA0RG_0LF---_0LD0RE_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19582_14 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RA_0LA0RG_0LF---_0RB0LD_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
