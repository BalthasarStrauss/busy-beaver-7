(* SBC7_14638.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14638) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14638_00 : ~halts (TM_from_str "1RB0RC_1LA0RA_1RB1LD_0LE0LE_1LF1LF_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LA_1LB1RD_0RE0RE_1RF1RF_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14638_01 : ~halts (TM_from_str "1RB0RC_1LA0RA_1RB1LD_0LE0LE_1RD1LF_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LA_1LB1RD_0RE0RE_1LD1RF_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14638_02 : ~halts (TM_from_str "1RB0RC_1LA0RA_1RB1LD_0LE0RG_1LF0RD_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LA_1LB1RD_0RE0LG_1RF0LD_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14638_03 : ~halts (TM_from_str "1RB0RC_1LA0RA_1RB1LD_0LE0RG_1LF1LB_0RE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LA_1LB1RD_0RE0LG_1RF1RB_0LE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14638_04 : ~halts (TM_from_str "1RB0RC_1LA0RA_1RB1LD_0LE0RG_1LF1LB_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LA_1LB1RD_0RE0LG_1RF1RB_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14638_05 : ~halts (TM_from_str "1RB0RC_1LA0RA_1RB1LD_0LE0RG_1LF1LF_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LA_1LB1RD_0RE0LG_1RF1RF_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14638_06 : ~halts (TM_from_str "1RB0RC_1LA0RA_1RB1LD_0LE0RG_1RD1LF_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LA_1LB1RD_0RE0LG_1LD1RF_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_14638_07 : ~halts (TM_from_str "1RB0RC_1LA0RA_1RB1RD_1LE0RG_---0LF_1LG1RG_1LC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B D [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100101 d1=100100 d1a=- *)
Lemma sbc7_14638_08 : ~halts (TM_from_str "1RB0RC_1LA0RA_1RG1RD_1LE0RB_0LB0LF_1LD1RD_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;1;1;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14638_09 : ~halts (TM_from_str "1RB0RC_1LA0RC_0RD1RC_1LD1LE_1LB0LF_1LE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LC_0LD1LC_1RD1RE_1RB0RF_1RE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14638_10 : ~halts (TM_from_str "1RB0RC_1LA0RC_0RD1RC_1LD1LE_1LB0LF_1LE1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LC_0LD1LC_1RD1RE_1RB0RF_1RE1RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14638_11 : ~halts (TM_from_str "1RB0RC_1LA0RC_1LD0RD_0LE0RF_0RB1LC_0LE0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LC_1RD0LD_0RE0LF_0LB1RC_0RE0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14638_12 : ~halts (TM_from_str "1RB0RC_1LA0RC_1LF1RD_0RE0LG_1LA0RG_0LD---_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14638_13 : ~halts (TM_from_str "1RB0RC_1LA0RD_0RD0LD_1LE1RF_1LA0RC_0RE0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14638_14 : ~halts (TM_from_str "1RB0RC_1LA0RD_0RD0LD_1LE1RF_1LA0RC_0RE1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
