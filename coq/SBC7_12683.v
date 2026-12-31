(* SBC7_12683.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12683) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12683_00 : ~halts (TM_from_str "1RB0LA_0LC0LG_1RE0LD_1LC1RD_1RF0RB_0RA0RE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12683_01 : ~halts (TM_from_str "1RB0LA_0LC0RA_1RD1LB_0RE---_1LG1RF_0RG1RB_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=011110 d1a=- *)
Lemma sbc7_12683_02 : ~halts (TM_from_str "1RB0LA_0LC0RD_0LD1LB_0RE0LG_1RF---_1RG0LG_1LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [0;1;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=011110 d1a=- *)
Lemma sbc7_12683_03 : ~halts (TM_from_str "1RB0LA_0LC0RD_0LD1LB_0RE0LG_1RF---_1RG1LG_1LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [0;1;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12683_04 : ~halts (TM_from_str "1RB0LA_0LC0RD_1LG0RD_1RE---_1LF0RF_0RB0LC_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12683_05 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE0LF_1LA0RF_0RB1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12683_06 : ~halts (TM_from_str "1RB0LA_0LC1RA_0RG0RD_1RE---_1LE0LF_1LB1RC_1RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12683_07 : ~halts (TM_from_str "1RB0LA_0LC1RD_1RE1LA_0LD0RE_1RF---_1LG0RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12683_08 : ~halts (TM_from_str "1RB0LA_0LC1RE_0RE1LD_0LC0LF_1LA0RC_0RG0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LE_0LE1RD_0RC0RF_1RA0LC_0LG0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A G [0] [0] [0;1;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12683_09 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB1LA_0RF---_1LG0RD_0LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12683_10 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB1LA_0RF---_1RG0RD_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12683_11 : ~halts (TM_from_str "1RB0LA_0LC1RF_0LD1LC_1RE1RF_1RB---_0RA0RG_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12683_12 : ~halts (TM_from_str "1RB0LA_0LC1RF_1RE1RD_0RB0LG_0LE1LA_0RG---_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12683_13 : ~halts (TM_from_str "1RB0LA_0RC---_0LD0RE_1RE1LD_1LF0LF_0RA0LG_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_0RD0LE_1LE1RD_1RF0RF_0LA0RG_0LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12683_14 : ~halts (TM_from_str "1RB0LA_0RC---_0LD1RD_0RE0LF_1LF1RB_0LG0RA_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_0RD1LD_0LE0RF_1RF1LB_0RG0LA_1LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
