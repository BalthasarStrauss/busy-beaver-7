(* SBC7_19648.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19648) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19648_00 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0RD_1RC1LA_1LF1LG_0LC0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0LD_1LC1RA_1RF1RG_0RC0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19648_01 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0RD_1RC1LD_1LF0LG_0LC0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0LD_1LC1RD_1RF0RG_0RC0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19648_02 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0RD_1RC1LD_1LF1LG_0LC0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0LD_1LC1RD_1RF1RG_0RC0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19648_03 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA1LB_1RC1RD_1RB1LF_0LC0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA1RB_1LC1LD_1LB1RF_0RC0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19648_04 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA1LB_1RC1RD_1RB1LF_0LE0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA1RB_1LC1LD_1LB1RF_0RE0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19648_05 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA1LD_0RE0LB_1LF0RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA1RD_0LE0RB_1RF0LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19648_06 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LE0RD_0LE1LB_0RF0LG_1RC0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RE0LD_0RE1RB_0LF0RG_1LC0RD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19648_07 : ~halts (TM_from_str "1RB1LE_0LC0RD_1RA1LA_0LE---_0RF0LA_0RG0LD_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1LA1RA_0RE---_0LF0RA_0LG0RD_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19648_08 : ~halts (TM_from_str "1RB1LE_0LC0RD_1RD0RB_1RE0RF_1LA0LE_1RG1LF_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19648_09 : ~halts (TM_from_str "1RB1LE_0LC0RD_1RD0RB_1RE1RF_1LA0LE_---0LG_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19648_10 : ~halts (TM_from_str "1RB1LE_0LC0RE_0LA0RD_1LA0LB_1LF0RC_0LA1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_0RA0LD_1RA0RB_1RF0LC_0RA1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19648_11 : ~halts (TM_from_str "1RB1LE_0LC0RE_0LA0RD_1LA0LB_1LF0RC_0LA1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_0RA0LD_1RA0RB_1RF0LC_0RA1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19648_12 : ~halts (TM_from_str "1RB1LE_0LC0RE_0LA0RD_1LA0LF_1LC0RC_1LG0RB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_0RA0LD_1RA0RF_1RC0LC_1RG0LB_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19648_13 : ~halts (TM_from_str "1RB1LE_0LC0RE_0LA0RD_1LA1LD_1LF0RC_0LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LE_0RA0LD_1RA1RD_1RF0LC_0RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010001 d1=001001 d1a=001 *)
Lemma sbc7_19648_14 : ~halts (TM_from_str "1RB1LE_0LC0RE_0LA1RD_0RB0LF_1LC1RF_0RC0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [0;1;1] [1] [0;1;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;0;1] 15000%N. Qed.
