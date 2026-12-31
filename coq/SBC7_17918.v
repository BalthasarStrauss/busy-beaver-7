(* SBC7_17918.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17918) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_17918_00 : ~halts (TM_from_str "1RB0RD_1LC1LE_1LG0LD_0RD1RA_0LF1LF_1LB1LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RE_1RG0RD_0LD1LA_0RF1RF_1RB1RF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_17918_01 : ~halts (TM_from_str "1RB0RD_1LC1LE_1LG0LD_0RD1RA_0LF1LF_1LB1LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RE_1RG0RD_0LD1LA_0RF1RF_1RB1RF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_17918_02 : ~halts (TM_from_str "1RB0RD_1LC1LE_1LG0LD_0RD1RA_0LF1RF_1LB1LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RE_1RG0RD_0LD1LA_0RF1LF_1RB1RF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_17918_03 : ~halts (TM_from_str "1RB0RD_1LC1LE_1LG0LD_0RD1RA_0LF1RF_1LB1LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RE_1RG0RD_0LD1LA_0RF1LF_1RB1RF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=111 *)
Lemma sbc7_17918_04 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA1LB_1RG1RE_1RF0LB_---0RC_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RE_1LA1RB_1LG1LE_1LF0RB_---0LC_0RG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B E [0] [1] [1;0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=111 *)
Lemma sbc7_17918_05 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA1LB_1RG1RE_1RF0LB_---0RC_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RE_1LA1RB_1LG1LE_1LF0RB_---0LC_1LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B E [0] [1] [1;0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=111 *)
Lemma sbc7_17918_06 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA1LB_1RG1RE_1RF0LB_---0RC_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RE_1LA1RB_1LG1LE_1LF0RB_---0LC_1LB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B E [0] [1] [1;0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17918_07 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RA1LD_0RE0LC_0RB0LF_0LG---_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RG_1LA1RD_0LE0RC_0LB0RF_0RG---_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17918_08 : ~halts (TM_from_str "1RB0RD_1LC1RB_0LD1LD_0RE0LC_1RA0LF_0LG---_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_0RD1RD_0LE0RC_1LA0RF_0RG---_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17918_09 : ~halts (TM_from_str "1RB0RD_1LC1RB_0LD1LD_0RE0LC_1RA0LF_0LG---_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_0RD1RD_0LE0RC_1LA0RF_0RG---_1RE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17918_10 : ~halts (TM_from_str "1RB0RD_1LC1RB_1LE1RD_1RA0RC_1LF0LG_1LD1LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_1RE1LD_1LA0LC_1RF0RG_1RD1RE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17918_11 : ~halts (TM_from_str "1RB0RD_1LC1RB_1LF1LD_0RE0LC_1RA0LF_0LG---_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_1RF1RD_0LE0RC_1LA0RF_0RG---_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17918_12 : ~halts (TM_from_str "1RB0RD_1LC1RB_1LF1LD_0RE0LC_1RA0LF_0LG---_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_1RF1RD_0LE0RC_1LA0RF_0RG---_1RE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17918_13 : ~halts (TM_from_str "1RB0RD_1LC1RB_1LF1LD_1RE0LC_0RA1LB_0LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_1RF1RD_1LE0RC_0LA1RB_0RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17918_14 : ~halts (TM_from_str "1RB0RD_1LC1RB_1LF1LD_1RE0LC_0RA1LB_0LD0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_1RF1RD_1LE0RC_0LA1RB_0RD0RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
