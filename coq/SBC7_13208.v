(* SBC7_13208.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13208) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13208_00 : ~halts (TM_from_str "1RB---_1RC1LE_0LD1LA_0RG0LE_0LF0RE_1RD1LC_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_0RD1RA_0LG0RE_0RF0LE_1LD1RC_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13208_01 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0LD_1LE1RF_0LB0RC_0RE0RG_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13208_02 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RD_0LF1LB_1RB0LF_1LG0LB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LD_0RF1RB_1LB0RF_1RG0RB_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13208_03 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE0RE_0LB0RE_0LC1RG_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE0LE_0RB0LE_0RC1LG_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13208_04 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE1LG_0LB1LA_0LC0RG_0RG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE1RG_0RB1RA_0RC0LG_0LG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13208_05 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE1RC_0LB0RB_0LC1RG_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE1LC_0RB0LB_0RC1LG_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13208_06 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LG_1LE0RE_0LB1LG_0LC0RD_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RG_1RE0LE_0RB1RG_0RC0LD_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_13208_07 : ~halts (TM_from_str "1RB---_1RC1LG_1LD1RE_1LB0LD_1LF0RB_0LA1RE_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_1RD1LE_1RB0RD_1RF0LB_0RA1LE_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B D [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13208_08 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_1RC0LE_1LF1LC_1LA0LG_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LB_1LC0RE_1RF1RC_1RA0RG_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13208_09 : ~halts (TM_from_str "1RB---_1RC1RC_0RD0RE_0LE0LB_1RF1LG_1LE0RA_0LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LC_0LD0LE_0RE0RB_1LF1RG_1RE0LA_0RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G E [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13208_10 : ~halts (TM_from_str "1RB---_1RC1RE_0LD1LC_1RA1RE_1RF0RG_0LC0LC_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13208_11 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1RD_0RE1LB_1RF0RB_1LB0LG_0LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D B [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000000 d1=000010 d1a=1 *)
Lemma sbc7_13208_12 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LE_1LC0RF_1LD0LC_1LA0RC_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1LD0RE_1RC0LF_1RD0RC_1RA0LC_1LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [0] [1] [0] [0;0;0;0;0;0] [0;0;0;0;1;0] [1;1;1;1;1;1] [1] [0;0;0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13208_13 : ~halts (TM_from_str "1RB0LA_0LC0RA_1RF0RD_0LE0RG_1LB1RC_0RE1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13208_14 : ~halts (TM_from_str "1RB0LA_0LC0RD_0RF1LA_1RE0RG_1RF0RC_1LC0RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
