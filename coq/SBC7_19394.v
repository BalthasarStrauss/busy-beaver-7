(* SBC7_19394.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19394) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19394_00 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LE_1LE0RA_1LF1LG_1LC1LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RE_1RE0LA_1RF1RG_1RC1RF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19394_01 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LE_1LE0RA_1LF1LG_1LC1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RE_1RE0LA_1RF1RG_1RC1RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19394_02 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LE_1LE1LG_1LF0RA_1LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RE_1RE1RG_1RF0LA_1RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19394_03 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LE_1RC0RF_0LF0LG_1LA0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19394_04 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RD0LD_0RF0RE_0LF---_1LG1RC_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_19394_05 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RD1LD_0LA1RE_0RD1RF_0RB0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D B [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19394_06 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0LA_1LA0LE_1LF1RG_0RB---_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0RA_1RA0RE_1RF1LG_0LB---_1LD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19394_07 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0LA_1LA0LE_1LF1RG_0RG---_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0RA_1RA0RE_1RF1LG_0LG---_1LD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19394_08 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0LD_1LA0LB_0RF---_1LB1RG_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0RD_1RA0RB_0LF---_1RB1LG_0LF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19394_09 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0LD_1LA0LG_0RF0RE_1LB1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0RD_1RA0RG_0LF0LE_1RB1LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19394_10 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0LD_1LA0LG_0RF0RE_1LG1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0RD_1RA0RG_0LF0LE_1RG1LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19394_11 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0LG_1LA0LB_0RF0RE_1LB1RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0RG_1RA0RB_0LF0LE_1RB1LE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19394_12 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0LG_1LA0LB_0RF0RE_1LB1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0RG_1RA0RB_0LF0LE_1RB1LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19394_13 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RA_1LA0LB_0RF---_1LB1RG_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0LA_1RA0RB_0LF---_1RB1LG_0LF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19394_14 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RA_1LA0LB_0RF0RG_1LB1RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0LA_1RA0RB_0LF0LG_1RB1LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
