(* SBC7_16523.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16523) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16523_00 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1RE_0RE---_0RG1LF_0LA0LD_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD1LE_0LE---_0LG1RF_0RA0RD_0RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16523_01 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD0LA_0RE0RC_1LE1LF_1LB0LA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD0RA_0LE0LC_1RE1RF_1RB0RA_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16523_02 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD0LA_1LE0RC_---1LF_1LB0LA_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD0RA_1RE0LC_---1RF_1RB0RA_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16523_03 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1LC_0RE0RC_1LE1LF_1LB0LA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1RC_0LE0LC_1RE1RF_1RB0RA_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16523_04 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1LC_1LE0RC_---1LF_1LB0LA_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1RC_1RE0LC_---1RF_1RB0RA_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16523_05 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1LE_0RE0LA_1LF0RF_0LC1RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1RE_0LE0RA_1RF0LF_0RC1LD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16523_06 : ~halts (TM_from_str "1RB1LG_0RC0LG_0RD0LD_0RE1RB_1LF0LF_0LA---_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RG_0LD0RD_0LE1LB_1RF0RF_0RA---_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16523_07 : ~halts (TM_from_str "1RB1LG_0RC0LG_0RD0LD_1LE1LA_0LF0RC_0LA---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RG_0LD0RD_1RE1RA_0RF0LC_0RA---_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16523_08 : ~halts (TM_from_str "1RB1LG_0RC0LG_0RD1LF_0RE1RB_1LB0LF_0LA---_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RG_0LD1RF_0LE1LB_1RB0RF_0RA---_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16523_09 : ~halts (TM_from_str "1RB1LG_0RC0LG_0RD1LF_0RE1RB_1LF0LF_0LA---_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RG_0LD1RF_0LE1LB_1RF0RF_0RA---_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16523_10 : ~halts (TM_from_str "1RB1LG_0RC0LG_1LD0RD_0LE1RB_0RF1LC_0LA---_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RG_1RD0LD_0RE1LB_0LF1RC_0RA---_0LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C D A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16523_11 : ~halts (TM_from_str "1RB1LG_0RC0LG_1LD0RD_0LE1RB_0RF1LC_0LA---_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RG_1RD0LD_0RE1LB_0LF1RC_0RA---_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C D A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16523_12 : ~halts (TM_from_str "1RB1LG_0RC0RA_0LD0LF_1LE0LB_0RF1LC_1LD1LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_0RD0RF_1RE0RB_0LF1RC_1RD1RA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16523_13 : ~halts (TM_from_str "1RB1LG_0RC0RA_0LD1RA_1LE0LB_1RC0LF_1LE1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16523_14 : ~halts (TM_from_str "1RB1LG_0RC0RA_0LD1RA_1LE0RF_1RC0LD_1LC1RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
