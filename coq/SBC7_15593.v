(* SBC7_15593.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15593) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15593_00 : ~halts (TM_from_str "1RB1LC_1LA0LC_1RD1RB_1RE0LB_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15593_01 : ~halts (TM_from_str "1RB1LC_1LA0LC_1RD1RB_1RE0LB_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=100101 d1=110101 d1a=11 *)
Lemma sbc7_15593_02 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LB---_1LD1RE_1RF1LF_0RA0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RB---_1RD1LE_1LF1RF_0LA0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B E [1] [1] [1;0] [1] [1;0;0;1;0;1] [1;1;0;1;0;1] [1;0;1;0;1;0] [1;1] [0;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=100101 d1=110101 d1a=11 *)
Lemma sbc7_15593_03 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LB---_1LF1RE_1RF1LF_0RA0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RB---_1RF1LE_1LF1RF_0LA0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B E [1] [1] [1;0] [1] [1;0;0;1;0;1] [1;1;0;1;0;1] [1;0;1;0;1;0] [1;1] [0;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=100101 d1=110101 d1a=11 *)
Lemma sbc7_15593_04 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LB---_1RG1RE_1RF1LF_0RA0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RB---_1LG1LE_1LF1RF_0LA0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B E [1] [1] [1;0] [1] [1;0;0;1;0;1] [1;1;0;1;0;1] [1;0;1;0;1;0] [1;1] [0;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_15593_05 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LB0RF_0RB1LE_1RC0RA_0RG---_1RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RB0LF_0LB1RE_1LC0LA_0LG---_1LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_15593_06 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LB0RF_1LE1LE_1RC1LB_0RG---_1RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RB0LF_1RE1RE_1LC1RB_0LG---_1LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_15593_07 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LB0RF_1RG1LE_1RC0RA_0RG---_1RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RB0LF_1LG1RE_1LC0LA_0LG---_1LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15593_08 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD0LA_1LE0RF_1RD1LG_0LG1RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD0RA_1RE0LF_1LD1RG_0RG1LD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15593_09 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD0LA_1LE1RF_1RD0LF_1RB0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD0RA_1RE1LF_1LD0RF_1LB0RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15593_10 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD0LA_1LE1RF_1RD1LF_1RB0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD0RA_1RE1LF_1LD1RF_1LB0RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15593_11 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD0RE_1LE1RF_1RD1LG_1RB0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD0LE_1RE1LF_1LD1RG_1LB0RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_15593_12 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD1RF_1LB1LE_1RA0RC_0RG0RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD1LF_1RB1RE_1LA0LC_0LG0LE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B D [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_15593_13 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD1RF_1LB1LE_1RF---_0RD0RG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD1LF_1RB1RE_1LF---_0LD0LG_1LA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D C [1] [0] [0;0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_15593_14 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD1RG_0LB1RE_0RF0LG_0RC---_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD1LG_0RB1LE_0LF0RG_0LC---_0LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D C [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.
