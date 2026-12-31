(* SBC7_15170.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15170) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15170_00 : ~halts (TM_from_str "1RB0RG_1LC0LG_1LE1LD_1LC0LC_1LF0RG_0RE---_1LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RG_1RE1RD_1RC0RC_1RF0LG_0LE---_1RA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15170_01 : ~halts (TM_from_str "1RB0RG_1LC0LG_1LE1LD_1LC0LC_1LF1LF_0RA---_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RG_1RE1RD_1RC0RC_1RF1RF_0LA---_0RA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15170_02 : ~halts (TM_from_str "1RB0RG_1LC0LG_1LE1LD_1LC0LC_1LF1LF_0RA---_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RG_1RE1RD_1RC0RC_1RF1RF_0LA---_0RG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15170_03 : ~halts (TM_from_str "1RB0RG_1LC0LG_1LE1LD_1LC0LC_1LF1LF_0RA---_1LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RG_1RE1RD_1RC0RC_1RF1RF_0LA---_1RA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15170_04 : ~halts (TM_from_str "1RB0RG_1LC0LG_1RD1LC_1LE0RC_---0LF_1LB1LA_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RG_1LD1RC_1RE0LC_---0RF_1RB1RA_0RE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15170_05 : ~halts (TM_from_str "1RB0RG_1LC0LG_1RE0LD_1LB0RF_0RA0RD_1RE---_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RG_1LE0RD_1RB0LF_0LA0LD_1LE---_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_15170_06 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LA0LD_0RE1LC_1LF1RB_1LD---_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0RA0RD_0LE1RC_1RF1LB_1RD---_1RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [1] [0] [1] [0] [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15170_07 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LC0LD_1LE1RC_1RB0LF_1LD0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0RC0RD_1RE1LC_1LB0RF_1RD0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15170_08 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LC0LD_1LE1RC_1RB0LF_1LD0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0RC0RD_1RE1LC_1LB0RF_1RD0LE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15170_09 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LC0LD_1LE1RC_1RB0LF_1LD0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0RC0RD_1RE1LC_1LB0RF_1RD0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15170_10 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LC0LD_1LE1RC_1RF0LF_1LD0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0RC0RD_1RE1LC_1LF0RF_1RD0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_15170_11 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD0LB_0LE0RB_0LF---_1RF1LG_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B D [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15170_12 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD0LB_0LE0RB_1LF0RE_1RG---_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D D G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15170_13 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD0LB_1LE0RB_1LF1RG_1RE---_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D D G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15170_14 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD1LC_1RD0RE_0RF1LA_---0LG_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [0] [1] [0] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
