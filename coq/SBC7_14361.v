(* SBC7_14361.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14361) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14361_00 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LB1RC_1LE1RF_0LF0LD_0LA0RC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RB1LC_1RE1LF_0RF0RD_0RA0LC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14361_01 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LB1RC_1LE1RF_1LF0LD_0LA0RC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RB1LC_1RE1LF_1RF0RD_0RA0LC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14361_02 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LD1RA_0LE0RF_1RB0LB_---0RG_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_14361_03 : ~halts (TM_from_str "1RB0LG_0RC1LE_0LD0RD_1LE0RA_1LA0LF_1RB0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_0RD0LD_1RE0LA_1RA0RF_1LB0RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B G [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_14361_04 : ~halts (TM_from_str "1RB0LG_0RC1LE_0LD0RD_1LE0RA_1LA0LF_1RB0LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_0RD0LD_1RE0LA_1RA0RF_1LB0RB_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B G [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14361_05 : ~halts (TM_from_str "1RB0LG_0RC1LE_0LD1RA_1RE0RB_1LF0RD_---0LA_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14361_06 : ~halts (TM_from_str "1RB0LG_0RC1LE_0RD0LA_1LA0LA_0RA0LF_1LB0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_0LD0RA_1RA0RA_0LA0RF_1RB0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14361_07 : ~halts (TM_from_str "1RB0LG_0RC1LE_0RD0LA_1LA1LB_0RA0LF_1LB0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_0LD0RA_1RA1RB_0LA0RF_1RB0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14361_08 : ~halts (TM_from_str "1RB0LG_0RC1LE_0RD0RB_1LA1RA_---0LF_0LA0LA_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_14361_09 : ~halts (TM_from_str "1RB0LG_0RC1LE_0RD0RB_1LA1RA_---0LF_1RA0LA_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A B [0] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_14361_10 : ~halts (TM_from_str "1RB0LG_0RC1LE_0RD0RB_1LA1RA_---0LF_1RA0LA_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A B [0] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14361_11 : ~halts (TM_from_str "1RB0LG_0RC1LE_0RD0RB_1LE1RA_0LF---_0LA0LB_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1111 d1a=1111 *)
Lemma sbc7_14361_12 : ~halts (TM_from_str "1RB0LG_0RC1LE_0RD0RE_1LD0LE_0LF0LE_1RG1LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_0LD0LE_1RD0RE_0RF0RE_1LG1RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [0;1] [0] [0;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14361_13 : ~halts (TM_from_str "1RB0LG_0RC1LE_0RD0RE_1LD1LE_0LA0LF_0RE---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_0LD0LE_1RD1RE_0RA0RF_0LE---_1RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E G [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14361_14 : ~halts (TM_from_str "1RB0LG_0RC1LE_0RD0RE_1LD1LE_0LA0LF_1RB---_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_0LD0LE_1RD1RE_0RA0RF_1LB---_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E G [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.
