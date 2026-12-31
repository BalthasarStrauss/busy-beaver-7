(* SBC7_19396.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19396) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19396_00 : ~halts (TM_from_str "1RB1LC_0LA0RG_0LD0RB_1RE0LE_0RF1RB_1LC1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19396_01 : ~halts (TM_from_str "1RB1LC_0LA0RG_0LD1LE_1RE0LE_0RF1RB_1LC1RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19396_02 : ~halts (TM_from_str "1RB1LC_0LA0RG_0LD1LF_0RE0LB_1LF1LG_0LG---_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LG_0RD1RF_0LE0RB_1RF1RG_0RG---_1LD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19396_03 : ~halts (TM_from_str "1RB1LC_0LA0RG_1RD0LB_1RF0RE_0RD0LA_1LC0RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_19396_04 : ~halts (TM_from_str "1RB1LC_0LA1LC_1LD1RF_0LE0RG_1RA1LC_0RD0RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_19396_05 : ~halts (TM_from_str "1RB1LC_0LA1LC_1LD1RF_0LE0RG_1RA1RB_0RD0RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19396_06 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD0LD_1LA0LB_1LB1RF_0RE0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_0RD0RD_1RA0RB_1RB1LF_0LE0LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19396_07 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD0LD_1LA0LG_1LB1RF_0RE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_0RD0RD_1RA0RG_1RB1LF_0LE0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19396_08 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD0LD_1LA0LG_1LG1RF_0RE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_0RD0RD_1RA0RG_1RG1LF_0LE0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19396_09 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD0LG_1LA0LB_1LB1RF_0RE0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_0RD0RG_1RA0RB_1RB1LF_0LE0LF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19396_10 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD0LG_1LA0LB_1LB1RF_0RE0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_0RD0RG_1RA0RB_1RB1LF_0LE0LF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19396_11 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD0RA_1LA0LB_---1RF_0RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_0RD0LA_1RA0RB_---1LF_0LG0LF_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19396_12 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD0RA_1LA0LB_1LB1RF_0RE0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_0RD0LA_1RA0RB_1RB1LF_0LE0LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19396_13 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD0RA_1LA0LB_1LG1RF_0RE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_0RD0LA_1RA0RB_1RG1LF_0LE0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19396_14 : ~halts (TM_from_str "1RB1LC_0LA1LE_0LD0RA_1LA0LG_1LG1RF_0RE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1RE_0RD0LA_1RA0RG_1RG1LF_0LE0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
