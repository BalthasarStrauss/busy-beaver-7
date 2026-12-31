(* SBC7_14635.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14635) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14635_00 : ~halts (TM_from_str "1RB0RC_1LA---_1RA0RD_1LE1RG_0LF1RA_0LG0RD_1RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14635_01 : ~halts (TM_from_str "1RB0RC_1LA---_1RA1RD_0LE0RE_1RC0LF_1LG0RA_1LC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_14635_02 : ~halts (TM_from_str "1RB0RC_1LA---_1RF0LD_1LE1LD_1LC0RA_1RG0RF_0RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F G [0] [1] [1;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_14635_03 : ~halts (TM_from_str "1RB0RC_1LA---_1RG0LD_0RE1LF_1LF1RC_0LC1RA_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D C F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14635_04 : ~halts (TM_from_str "1RB0RC_1LA---_1RG0LD_1LE0LC_1RF0RE_0RA1LD_1RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_14635_05 : ~halts (TM_from_str "1RB0RC_1LA---_1RG0RD_1LE1RA_1LF1LC_1LG0LE_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA---_1LG0LD_1RE1LA_1RF1RC_1RG0RE_1LE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14635_06 : ~halts (TM_from_str "1RB0RC_1LA0LC_0LD1LC_1RD1RE_1RB0RF_0RA0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14635_07 : ~halts (TM_from_str "1RB0RC_1LA0LD_---0RD_0LE1RF_1RF1LG_0RG0LB_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RD_---0LD_0RE1LF_1LF1RG_0LG0RB_1RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14635_08 : ~halts (TM_from_str "1RB0RC_1LA0LD_0LF1LD_0LE0RE_1RF1LC_1RB1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RD_0RF1RD_0RE0LE_1LF1RC_1LB1LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14635_09 : ~halts (TM_from_str "1RB0RC_1LA0LD_0LF1LD_0LE0RG_1LF1LC_1RA0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RD_0RF1RD_0RE0LG_1RF1RC_1LA0RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_14635_10 : ~halts (TM_from_str "1RB0RC_1LA0LD_1LF1LA_1RE0RD_1LF0RA_1LB1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RD_1RF1RA_1LE0LD_1RF0LA_1RB1RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14635_11 : ~halts (TM_from_str "1RB0RC_1LA0LE_0RD1RC_1LD1LB_1LB0LF_0LG1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RE_0LD1LC_1RD1RB_1RB0RF_0RG1RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14635_12 : ~halts (TM_from_str "1RB0RC_1LA0LE_0RD1RC_1LD1LB_1LB1LF_0LG0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RE_0LD1LC_1RD1RB_1RB1RF_0RG0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14635_13 : ~halts (TM_from_str "1RB0RC_1LA0LE_0RD1RC_1LD1LB_1LB1LF_0LG0RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RE_0LD1LC_1RD1RB_1RB1RF_0RG0LB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14635_14 : ~halts (TM_from_str "1RB0RC_1LA0LE_0RD1RC_1LD1LB_1LB1LF_1LG0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RE_0LD1LC_1RD1RB_1RB1RF_1RG0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
