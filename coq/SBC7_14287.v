(* SBC7_14287.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14287) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14287_00 : ~halts (TM_from_str "1RB0LF_1RC0RD_1RD---_1RE0LF_1LD0RG_1LA1RF_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14287_01 : ~halts (TM_from_str "1RB0LF_1RC0RE_0LD1RG_0LE1LD_1RF1RG_1RC---_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_14287_02 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD0RB_1LE0LD_0LA0RG_1LD0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_0LD0LB_1RE0RD_0RA0LG_1RD0LA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [0] [1] [1;1;0] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14287_03 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD0RB_1RE0LD_0LA0LG_1LA1RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14287_04 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD0RG_1RE0LC_0LA---_1LA1RF_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14287_05 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD1LE_1LA0RD_1LF1LC_0LC1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_0LD1RE_1RA0LD_1RF1RC_0RC1LG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14287_06 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LC1LD_1LA1LD_0RA1RB_0LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RC1RD_1RA1RD_0LA1LB_0RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14287_07 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD---_1LA1LD_0RA1RB_0LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD---_1RA1RD_0LA1LB_0RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14287_08 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RA_1LB0LD_0RF0LB_1RA0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14287_09 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RA_1LB0LD_0RG0RF_1LD---_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14287_10 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RA_1RC1RE_0RC1LF_0RG0LF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14287_11 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RB_1LG0LE_1LA1LB_0LD1LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0LB_1RG0RE_1RA1RB_0RD1RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14287_12 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RE_---1RB_1LF0RF_0LA1LG_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0LE_---1LB_1RF0LF_0RA1RG_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14287_13 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RG_1LA1LD_---1RB_0LG1LG_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0LG_1RA1RD_---1LB_0RG1RG_0LC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14287_14 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RG_1LA1LD_---1RB_1RF1LG_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0LG_1RA1RD_---1LB_1LF1RG_0LC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.
