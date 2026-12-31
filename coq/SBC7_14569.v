(* SBC7_14569.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14569) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14569_00 : ~halts (TM_from_str "1RB0RB_1LC0LF_1RC0LD_1RE0LA_1RB1LF_---0RG_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14569_01 : ~halts (TM_from_str "1RB0RB_1LC0LG_0LE0RD_0LC0LD_1RF1LB_0RB1LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RG_0RE0LD_0RC0RD_1LF1RB_0LB1RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14569_02 : ~halts (TM_from_str "1RB0RB_1LC0LG_0LE1RD_0LD0LC_1RF1LB_0RB1LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RG_0RE1LD_0RD0RC_1LF1RB_0LB1RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14569_03 : ~halts (TM_from_str "1RB0RB_1LC0LG_0LF1LD_0RE---_1LA0RC_1RD1LE_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RG_0RF1RD_0LE---_1RA0LC_1LD1RE_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14569_04 : ~halts (TM_from_str "1RB0RB_1LC0LG_1LF0RD_0RE1RD_1LE1LB_0RC---_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RG_1RF0LD_0LE1LD_1RE1RB_0LC---_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14569_05 : ~halts (TM_from_str "1RB0RB_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC0RA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC0LA_1RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14569_06 : ~halts (TM_from_str "1RB0RB_1LC0RA_1LF0LD_1LE---_0RA0LC_1RG0LG_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_1RF0RD_1RE---_0LA0RC_1LG0RG_1LD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;0] [0] [0;1;1;0] [1;1;1;0] [0;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14569_07 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RF0LD_1LE0RA_1LF0LG_1RB0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_1LF0RD_1RE0LA_1RF0RG_1LB0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14569_08 : ~halts (TM_from_str "1RB0RB_1LC0RB_1RE0LD_1LE1RG_1RA0LF_1LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LB_1LE0RD_1RE1LG_1LA0RF_1RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14569_09 : ~halts (TM_from_str "1RB0RB_1LC0RB_1RE0LD_1LE1RG_1RF0LF_1LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LB_1LE0RD_1RE1LG_1LF0RF_1RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14569_10 : ~halts (TM_from_str "1RB0RB_1LC0RC_0LF0RD_0LF0LE_0LD---_1RG1LB_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LC_0RF0LD_0RF0RE_0RD---_1LG1RB_1RG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14569_11 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LF0RD_1LF0LE_0LD0LG_1RA1RE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LC_1RF0LD_1RF0RE_0RD0RG_1LA1LE_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14569_12 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LG0RD_1LG0LE_0LF1LB_1LG---_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LC_1RG0LD_1RG0RE_0RF1RB_1RG---_1LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14569_13 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LG1RD_0LB0LE_1LB0LF_1LG---_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LC_1RG1LD_0RB0RE_1RB0RF_1RG---_1LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14569_14 : ~halts (TM_from_str "1RB0RB_1LC0RD_---0LD_1RE1RA_0LF1RA_0LG1LF_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
