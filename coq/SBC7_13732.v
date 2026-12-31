(* SBC7_13732.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13732) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13732_00 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RB0RB_0LE0RD_1RC1LF_0LA0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_1LB0LB_0RE0LD_1LC1RF_0RA0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13732_01 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RB0RB_0LE0RD_1RC1LF_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_1LB0LB_0RE0LD_1LC1RF_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13732_02 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RB0RB_0LE0RD_1RC1LF_0LA0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_1LB0LB_0RE0LD_1LC1RF_0RA0RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13732_03 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RB0RB_0LE0RD_1RC1LF_0LA1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_1LB0LB_0RE0LD_1LC1RF_0RA1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13732_04 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RB0RB_0LE0RD_1RC1LF_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_1LB0LB_0RE0LD_1LC1RF_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13732_05 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RB0RB_0LE0RD_1RC1LF_0LA1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_1LB0LB_0RE0LD_1LC1RF_0RA1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13732_06 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RB0RB_0LE0RD_1RC1LF_0LA1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_1LB0LB_0RE0LD_1LC1RF_0RA1RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13732_07 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RB0RB_0LE0RD_1RC1LF_0LA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_1LB0LB_0RE0LD_1LC1RF_0RA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13732_08 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RD0RB_0LE0RD_1RA1LF_0LA0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_1LD0LB_0RE0LD_1LA1RF_0RA0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13732_09 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RD0RB_0LE0RD_1RA1LF_0LA1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_1LD0LB_0RE0LD_1LA1RF_0RA1RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13732_10 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RE0RB_0LC0RD_1RB0LF_---1LG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_1LE0LB_0RC0LD_1LB0RF_---1RG_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13732_11 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RE0RB_0LC1LE_0RF0LG_0LA0RD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_1LE0LB_0RC1RE_0LF0RG_0RA0LD_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13732_12 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RE0RB_0LE0RD_1RA1LF_0LA0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_1LE0LB_0RE0LD_1LA1RF_0RA0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13732_13 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RE0RB_0LE0RD_1RA1LF_0LA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_1LE0LB_0RE0LD_1LA1RF_0RA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13732_14 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RG0RB_0LE0RD_1RA1LF_0LA0LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_1LG0LB_0RE0LD_1LA1RF_0RA0RC_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
