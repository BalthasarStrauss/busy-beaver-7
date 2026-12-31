(* SBC7_15782.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15782) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15782_00 : ~halts (TM_from_str "1RB1LD_1LC1LE_1LA0LD_1RE1LG_1LF0RA_---1LG_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RE_1RA0RD_1LE1RG_1RF0LA_---1RG_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15782_01 : ~halts (TM_from_str "1RB1LD_1LC1LE_1LA0LD_1RE1LG_1LF0RA_---1RA_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RE_1RA0RD_1LE1RG_1RF0LA_---1LA_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15782_02 : ~halts (TM_from_str "1RB1LD_1LC1LE_1LA0LD_1RE1LG_1RF0RA_---1LA_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RE_1RA0RD_1LE1RG_1LF0LA_---1RA_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_15782_03 : ~halts (TM_from_str "1RB1LD_1LC1LE_1LF1RD_---0LB_1LF0LG_1RG1RA_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RE_1RF1LD_---0RB_1RF0RG_1LG1LA_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B E [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15782_04 : ~halts (TM_from_str "1RB1LD_1LC1LE_1RA0LB_1RF1RE_0RC0RD_1RE0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15782_05 : ~halts (TM_from_str "1RB1LD_1LC1LF_0LA0RA_0LE0RC_1RA0RF_0LC0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15782_06 : ~halts (TM_from_str "1RB1LD_1LC1LF_0LA1RD_0LE0RB_1LB0LC_0RG0RF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RF_0RA1LD_0RE0LB_1RB0RC_0LG0LF_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15782_07 : ~halts (TM_from_str "1RB1LD_1LC1LF_0RE0LD_1RE---_1LB0RA_0LE0LG_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RF_0LE0RD_1LE---_1RB0LA_0RE0RG_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15782_08 : ~halts (TM_from_str "1RB1LD_1LC1LF_1RA1LC_0RC0LE_1RF0LB_0RG---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RF_1LA1RC_0LC0RE_1LF0RB_0LG---_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15782_09 : ~halts (TM_from_str "1RB1LD_1LC1LG_0LE0RA_0LB0RE_0LF---_1RA0LD_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RG_0RE0LA_0RB0LE_0RF---_1LA0RD_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15782_10 : ~halts (TM_from_str "1RB1LD_1LC1LG_0LE0RA_0LB0RG_0LF---_1RA0LD_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RG_0RE0LA_0RB0LG_0RF---_1LA0RD_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15782_11 : ~halts (TM_from_str "1RB1LD_1LC1LG_0LE0RD_---0RB_0LF0LC_1RA1LB_0RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RG_0RE0LD_---0LB_0RF0RC_1LA1RB_0LG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15782_12 : ~halts (TM_from_str "1RB1LD_1LC1LG_1LA0LD_1RE1LF_1LD0RA_0LB0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RG_1RA0RD_1LE1RF_1RD0LA_0RB0RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15782_13 : ~halts (TM_from_str "1RB1LD_1LC1LG_1LA0LD_1RE1LF_1LD0RA_0LB0LC_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RG_1RA0RD_1LE1RF_1RD0LA_0RB0RC_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15782_14 : ~halts (TM_from_str "1RB1LD_1LC1LG_1LD1LB_0RE0LE_0RA0LF_1RD0LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RG_1RD1RB_0LE0RE_0LA0RF_1LD0RA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.
