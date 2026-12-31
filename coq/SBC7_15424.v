(* SBC7_15424.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15424) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15424_00 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0LE_0LA1RE_0RF0LG_1LE0RD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0RE_0RA1LE_0LF0RG_1RE0LD_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15424_01 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0LE_0LA1RF_0RF0LG_0RG0LE_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0RE_0RA1LF_0LF0RG_0LG0RE_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15424_02 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0LE_0LA1RG_0RF---_0RD0LD_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0RE_0RA1LG_0LF---_0LD0RD_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15424_03 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0LE_0LA1RG_0RF0LD_0RG1LC_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0RE_0RA1LG_0LF0RD_0LG1RC_0RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15424_04 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0LE_0LA1RG_0RF0LD_0RG1RD_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0RE_0RA1LG_0LF0RD_0LG1LD_0RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15424_05 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0LE_0LA1RG_0RF1LE_0RD0LD_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0RE_0RA1LG_0LF1RE_0LD0RD_0RC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15424_06 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0LG_0LE1RD_0RF1LC_0LA1LB_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0RG_0RE1LD_0LF1RC_0RA1RB_0LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15424_07 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RD_0LA0LE_0RF---_1RG0LD_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LD_0RA0RE_0LF---_1LG0RD_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15424_08 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RD_0LA0LE_0RF1LB_1RG0LD_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LD_0RA0RE_0LF1RB_1LG0RD_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15424_09 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RD_0LA0RE_0LF0LG_0RD1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LD_0RA0LE_0RF0RG_0LD1RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15424_10 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RD_0LA0RE_0LF0LG_1RE1LB_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LD_0RA0LE_0RF0RG_1LE1RB_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15424_11 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RD_0LA0RE_0RF0LF_0LG0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LD_0RA0LE_0LF0RF_0RG0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15424_12 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RD_0LA0RE_0RF0LG_0LD0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LD_0RA0LE_0LF0RG_0RD0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15424_13 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RD_0LA0RE_0RF0LG_0LD1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LD_0RA0LE_0LF0RG_0RD1RD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15424_14 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RD_0LA1LE_0RE0RF_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LD_0RA1RE_0LE0LF_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
