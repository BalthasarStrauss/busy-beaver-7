(* SBC7_19489.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19489) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19489_00 : ~halts (TM_from_str "1RB1LC_1LA---_0RD0LG_1RF0LE_0LC0RC_1LG0RE_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA---_0LD0RG_1LF0RE_0RC0LC_1RG0LE_1RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19489_01 : ~halts (TM_from_str "1RB1LC_1LA---_1LD1RG_1LE0LD_1RF0LC_1RB0RC_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA---_1RD1LG_1RE0RD_1LF0RC_1LB0LC_0RG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19489_02 : ~halts (TM_from_str "1RB1LC_1LA---_1RD1LG_0RA1RE_0RD0RF_0LG0RD_0LC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19489_03 : ~halts (TM_from_str "1RB1LC_1LA---_1RD1RF_0RA1RE_0RD0RF_0LG0RD_0LC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19489_04 : ~halts (TM_from_str "1RB1LC_1LA0LC_0LD0LG_1RE1LF_0RF0LB_1LC0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RC_0RD0RG_1LE1RF_0LF0RB_1RC0LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19489_05 : ~halts (TM_from_str "1RB1LC_1LA0LC_0LD1RE_1LE1LG_0RF0RC_1LC1RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RC_0RD1LE_1RE1RG_0LF0LC_1RC1LE_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19489_06 : ~halts (TM_from_str "1RB1LC_1LA0LC_1LD0LG_0RE0LD_0LB1RF_---0RG_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RC_1RD0RG_0LE0RD_0RB1LF_---0LG_1LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D C [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19489_07 : ~halts (TM_from_str "1RB1LC_1LA0LC_1LD0LG_0RE0LD_0LB1RF_---0RG_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RC_1RD0RG_0LE0RD_0RB1LF_---0LG_1LD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D C [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=111011 d1=111111 d1a=11 *)
Lemma sbc7_19489_08 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LB---_0RG1LE_1RF1LB_0RC0RD_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RB---_0LG1RE_1LF1RB_0LC0LD_0LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [0;1] [1] [1;1;1;0;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [1;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19489_09 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LB---_0RG1LE_1RF1LB_1LB0RD_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RB---_0LG1RE_1LF1RB_1RB0LD_0LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19489_10 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LB0RF_0RB1LE_1RC0RA_0RG---_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RB0LF_0LB1RE_1LC0LA_0LG---_0LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19489_11 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LB0RF_0RB1LE_1RC1LB_0RG---_1RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RB0LF_0LB1RE_1LC1RB_0LG---_1LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19489_12 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LB0RF_0RG1LE_1RC1LB_0RG---_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RB0LF_0LG1RE_1LC1RB_0LG---_0LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19489_13 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LB0RF_1LE1LE_1RC0RA_0RG---_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RB0LF_1RE1RE_1LC0LA_0LG---_0LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19489_14 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LB0RF_1LE1LE_1RC1LB_0RG---_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RD_1RB0LF_1RE1RE_1LC1RB_0LG---_0LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.
