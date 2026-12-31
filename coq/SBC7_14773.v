(* SBC7_14773.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14773) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14773_00 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RE1LD_1LE0LB_1LF0RF_0RA0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RG_1LE1RD_1RE0RB_1RF0LF_0LA0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=11 *)
Lemma sbc7_14773_01 : ~halts (TM_from_str "1RB0RD_1LC1RA_---0LD_1LE0RF_0LF1RA_1RA0LG_0LD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A B [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_14773_02 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LE1RA_1LC0RE_1LG0LF_0LG0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E A [0] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14773_03 : ~halts (TM_from_str "1RB0RD_1LC1RA_0RG0RA_0LE0RC_0LF---_1RC0LG_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=00 d1=01 d1a=11 *)
Lemma sbc7_14773_04 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LE1LD_0LC0RG_1LF0RE_1RB---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_1RE1RD_0RC0LG_1RF0LE_1LB---_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A C D [1] [0] [1] [0] [0;0] [0;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=00 d1=01 d1a=11 *)
Lemma sbc7_14773_05 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LE1LD_0LC0RG_1LF0RE_1RB---_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_1RE1RD_0RC0LG_1RF0LE_1LB---_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A C D [1] [0] [1] [0] [0;0] [0;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=101 d1=100 d1a=- *)
Lemma sbc7_14773_06 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LF0RA_1RE0LC_0LD---_1LG0RB_1LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B D [1] [1] [1] [1] [1;0;1] [1;0;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14773_07 : ~halts (TM_from_str "1RB0RD_1LC1RB_0LE0RA_1LE1LC_1LF0LG_1LA0RC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_0RE0LA_1RE1RC_1RF0RG_1RA0LC_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_14773_08 : ~halts (TM_from_str "1RB0RD_1LC1RB_0LF1LD_1LE0RC_0RA0LC_1RE1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_0RF1RD_1RE0LC_0LA0RC_1LE1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_14773_09 : ~halts (TM_from_str "1RB0RD_1LC1RB_1LA1RA_1LE0RF_1LC0LF_1LG0RE_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B D [1] [1] [1;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14773_10 : ~halts (TM_from_str "1RB0RD_1LC1RB_1RA0LB_0LE---_1RF0RF_1RG1RG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14773_11 : ~halts (TM_from_str "1RB0RD_1LC1RB_1RA0LB_1LE---_1RF0RF_0LA1RG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14773_12 : ~halts (TM_from_str "1RB0RD_1LC1RB_1RA0LB_1LE---_1RF0RF_0LB1RG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14773_13 : ~halts (TM_from_str "1RB0RD_1LC1RB_1RA0LB_1LE---_1RF0RF_1LB1RG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14773_14 : ~halts (TM_from_str "1RB0RD_1LC1RB_1RA0LB_1LE---_1RF0RF_1LC1RG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
