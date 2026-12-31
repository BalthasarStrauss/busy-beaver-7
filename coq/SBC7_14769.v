(* SBC7_14769.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14769) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14769_00 : ~halts (TM_from_str "1RB0RD_1LC1LA_0LF1RA_0LE1RB_0RB0LG_1RB1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_0RF1LA_0RE1LB_0LB0RG_1LB1RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14769_01 : ~halts (TM_from_str "1RB0RD_1LC1LA_0LF1RA_0LE1RB_0RB0LG_1RE1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_0RF1LA_0RE1LB_0LB0RG_1LE1RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14769_02 : ~halts (TM_from_str "1RB0RD_1LC1LA_0LF1RB_---1RE_0RB0LC_1RE1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_0RF1LB_---1LE_0LB0RC_1LE1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14769_03 : ~halts (TM_from_str "1RB0RD_1LC1LA_0LG1LD_0LE1LF_1RF1LB_0RA---_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_0RG1RD_0RE1RF_1LF1RB_0LA---_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E G [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14769_04 : ~halts (TM_from_str "1RB0RD_1LC1LA_0RA0LD_1LE0LF_1RC1LG_1RC---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_0LA0RD_1RE0RF_1LC1RG_1LC---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14769_05 : ~halts (TM_from_str "1RB0RD_1LC1LA_1LE0LD_0LC1RF_1LA0LA_0LA0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_1RE0RD_0RC1LF_1RA0RA_0RA0LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14769_06 : ~halts (TM_from_str "1RB0RD_1LC1LA_1LF1RA_0LE1RB_0RC0LF_0LG---_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_1RF1LA_0RE1LB_0LC0RF_0RG---_1LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14769_07 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RA1LD_0RE0LC_0RB0LF_0LG---_0LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_1LA1RD_0LE0RC_0LB0RF_0RG---_0RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14769_08 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RA1LD_0RE0LC_0RB0LF_0LG---_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_1LA1RD_0LE0RC_0LB0RF_0RG---_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14769_09 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RA1LD_0RE0LC_0RB0LF_0LG---_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_1LA1RD_0LE0RC_0LB0RF_0RG---_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14769_10 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RA1LD_0RE0LC_0RB0LF_0LG---_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_1LA1RD_0LE0RC_0LB0RF_0RG---_1LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14769_11 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RA1LD_0RE0LC_1RA0LF_0LG---_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_1LA1RD_0LE0RC_1LA0RF_0RG---_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14769_12 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RA1LD_0RE0LC_1RA0LF_0LG---_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_1LA1RD_0LE0RC_1LA0RF_0RG---_1RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14769_13 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RA1LD_0RE0LC_1RA0LF_0LG---_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_1LA1RD_0LE0RC_1LA0RF_0RG---_1RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14769_14 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RA1LD_0RE0LC_1RA0LF_0LG---_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_1LA1RD_0LE0RC_1LA0RF_0RG---_1LF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
