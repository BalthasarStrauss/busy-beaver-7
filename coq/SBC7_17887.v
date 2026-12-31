(* SBC7_17887.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17887) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17887_00 : ~halts (TM_from_str "1RB0RC_1LA0LG_0LE1RD_1LE1RA_1LB1LF_0LE0LB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_0RE1LD_1RE1LA_1RB1RF_0RE0RB_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F B [1] [1] [0;1;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;1;0;1;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17887_01 : ~halts (TM_from_str "1RB0RC_1LA0LG_0LF1LD_0LE0RB_1RF1LC_1RB0LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_0RF1RD_0RE0LB_1LF1RC_1LB0RD_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17887_02 : ~halts (TM_from_str "1RB0RC_1LA0LG_0RD1RC_1LD1LE_0LA0LF_0LB0LD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_0LD1LC_1RD1RE_0RA0RF_0RB0RD_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17887_03 : ~halts (TM_from_str "1RB0RC_1LA0LG_0RD1RC_1LE1LB_1LF---_0RA1LB_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_0LD1LC_1RE1RB_1RF---_0LA1RB_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17887_04 : ~halts (TM_from_str "1RB0RC_1LA0LG_0RD1RC_1LE1LB_1LF---_0RC1LB_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_0LD1LC_1RE1RB_1RF---_0LC1RB_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17887_05 : ~halts (TM_from_str "1RB0RC_1LA0LG_0RE1RD_1LE0RA_1LB1LF_0LE---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_0LE1LD_1RE0LA_1RB1RF_0RE---_1LD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17887_06 : ~halts (TM_from_str "1RB0RC_1LA0LG_0RE1RD_1LE0RA_1LB1LF_0LE---_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_0LE1LD_1RE0LA_1RB1RF_0RE---_1LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17887_07 : ~halts (TM_from_str "1RB0RC_1LA0LG_0RE1RD_1LE1RA_1LB1LF_0LE0LB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_0LE1LD_1RE1LA_1RB1RF_0RE0RB_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F B [1] [1] [0;1;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;1;0;1;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17887_08 : ~halts (TM_from_str "1RB0RC_1LA0LG_1LE1RD_1LE1RA_1LB1LF_0LE0LB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RG_1RE1LD_1RE1LA_1RB1RF_0RE0RB_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F B [1] [1] [0;1;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;1;0;1;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17887_09 : ~halts (TM_from_str "1RB0RC_1LA0RA_1LD1RC_0LG1LE_0LF0LD_0LB0LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LA_1RD1LC_0RG1RE_0RF0RD_0RB0RG_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17887_10 : ~halts (TM_from_str "1RB0RC_1LA0RA_1LD1RC_0LG1LE_1LF0LD_1LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LA_1RD1LC_0RG1RE_1RF0RD_1RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17887_11 : ~halts (TM_from_str "1RB0RC_1LA0RA_1LD1RC_1RE1LE_0LF0LD_0LB0LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LA_1RD1LC_1LE1RE_0RF0RD_0RB0RG_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17887_12 : ~halts (TM_from_str "1RB0RC_1LA0RC_---1RD_1LE0RC_1LF1RE_1LB1LG_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LC_---1LD_1RE0LC_1RF1LE_1RB1RG_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17887_13 : ~halts (TM_from_str "1RB0RC_1LA0RC_---1RD_1RE0RC_1LF0LC_1LB1LG_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LC_---1LD_1LE0LC_1RF0RC_1RB1RG_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17887_14 : ~halts (TM_from_str "1RB0RC_1LA0RC_---1RD_1RE0RC_1LF1RE_1LB1LG_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LC_---1LD_1LE0LC_1RF1LE_1RB1RG_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
