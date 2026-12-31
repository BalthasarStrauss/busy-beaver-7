(* SBC7_13643.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13643) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13643_00 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RF_0LE0RG_1RB1LC_0LA1LB_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LF_0RE0LG_1LB1RC_0RA1RB_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13643_01 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RF_0LE0RG_1RB1LC_0LE1LB_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LF_0RE0LG_1LB1RC_0RE1RB_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13643_02 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RF_0LE1LG_0RF1LC_0LA1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LF_0RE1RG_0LF1RC_0RA1LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13643_03 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RF_0LE1LG_1RB1LC_0LE1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LF_0RE1RG_1LB1RC_0RE1LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13643_04 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RG_0LE0LE_1RF1LC_1RB---_0LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LG_0RE0RE_1LF1RC_1LB---_0RF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13643_05 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RG_1RE0LF_---1LD_1RA1LC_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LG_1LE0RF_---1RD_1LA1RC_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13643_06 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD1LE_0LE0LG_0RF1LC_0LA0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD1RE_0RE0RG_0LF1RC_0RA0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13643_07 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD1LE_0LE0LG_0RF1LC_0LA0RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD1RE_0RE0RG_0LF1RC_0RA0LF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13643_08 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD1LE_0LE0RG_0RF1LC_0LA0RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD1RE_0RE0LG_0LF1RC_0RA0LF_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13643_09 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD1LF_0LE0LF_1RB1LC_0RG---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD1RF_0RE0RF_1LB1RC_0LG---_1LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13643_10 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD1LF_0LE0LG_1RB1LC_0RF0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD1RF_0RE0RG_1LB1RC_0LF0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13643_11 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD1LF_0LE0LG_1RB1LC_0RF0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD1RF_0RE0RG_1LB1RC_0LF0LD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13643_12 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD1LF_0LE0LG_1RB1LC_0RG---_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD1RF_0RE0RG_1LB1RC_0LG---_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13643_13 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD1LF_0LE0LG_1RB1LC_0RG---_0RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD1RF_0RE0RG_1LB1RC_0LG---_0LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13643_14 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD1LF_0LE1RB_1RB1LC_0RG---_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD1RF_0RE1LB_1LB1RC_0LG---_0LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
