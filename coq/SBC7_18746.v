(* SBC7_18746.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18746) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18746_00 : ~halts (TM_from_str "1RB0LG_0LC0LF_0RD1RD_0RE---_1LF1RA_0LA0RC_0LC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18746_01 : ~halts (TM_from_str "1RB0LG_0LC0LF_0RD1RD_0RE---_1LF1RA_0LA0RC_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18746_02 : ~halts (TM_from_str "1RB0LG_0LC0LF_1RE1LD_1LB0RB_0RD0LA_0RC---_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RF_1LE1RD_1RB0LB_0LD0RA_0LC---_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18746_03 : ~halts (TM_from_str "1RB0LG_0LC0LF_1RE1LD_1LB0RB_0RD1RG_0RC0LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RF_1LE1RD_1RB0LB_0LD1LG_0LC0RC_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_18746_04 : ~halts (TM_from_str "1RB0LG_0LC0LG_---0RD_1LE1RA_1LF0RB_1RC1LD_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RG_---0LD_1RE1LA_1RF0LB_1LC1RD_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=8 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18746_05 : ~halts (TM_from_str "1RB0LG_0LC0RA_1LA1RD_0RE---_1RF0LA_0RB1RC_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 8%nat F B F [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_18746_06 : ~halts (TM_from_str "1RB0LG_0LC0RA_1RD0RC_1LE0RB_1RC0LF_1LD0LA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [0] [1] [1;1;0] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18746_07 : ~halts (TM_from_str "1RB0LG_0LC0RB_0RA0RD_0LE---_1RF0LG_1LA0LD_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LB_0LA0LD_0RE---_1LF0RG_1RA0RD_1RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18746_08 : ~halts (TM_from_str "1RB0LG_0LC0RB_0RA0RD_0LE---_1RF1LC_1LA0LD_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LB_0LA0LD_0RE---_1LF1RC_1RA0RD_1RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18746_09 : ~halts (TM_from_str "1RB0LG_0LC0RB_0RA0RD_0LE---_1RF1LC_1LA0LD_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LB_0LA0LD_0RE---_1LF1RC_1RA0RD_1RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18746_10 : ~halts (TM_from_str "1RB0LG_0LC0RB_1LD1RD_0RE0RD_1LF1RA_0LA---_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18746_11 : ~halts (TM_from_str "1RB0LG_0LC0RB_1RF1LD_1LE0RB_0LC1RF_0RD0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LB_1LF1RD_1RE0LB_0RC1LF_0LD0RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18746_12 : ~halts (TM_from_str "1RB0LG_0LC0RC_---0RD_0RE1LB_1LF1RG_0LG1RA_1RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18746_13 : ~halts (TM_from_str "1RB0LG_0LC0RC_0LF1RD_0RE0LA_1LC1LG_1RB1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_0RF1LD_0LE0RA_1RC1RG_1LB1RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18746_14 : ~halts (TM_from_str "1RB0LG_0LC0RC_0LF1RD_0RE0LA_1LC1LG_1RD1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_0RF1LD_0LE0RA_1RC1RG_1LD1RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
