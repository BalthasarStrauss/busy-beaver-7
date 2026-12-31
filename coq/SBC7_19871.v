(* SBC7_19871.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19871) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_19871_00 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD0RA_1LE1LG_1LA0RB_1LC1LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD0LA_1RE1RG_1RA0LB_1RC1RF_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F C [1] [1] [0;1;0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_19871_01 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD0RF_1LE1LG_1LA0RB_1LC1LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD0LF_1RE1RG_1RA0LB_1RC1RF_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F C [1] [1] [0;1;0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19871_02 : ~halts (TM_from_str "1RB1LF_0RC1RE_1RD0LF_0LB1RB_1LF---_0RB0LG_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19871_03 : ~halts (TM_from_str "1RB1LF_0RC1RE_1RD0RC_0LB1RB_1LF---_0RB0LG_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19871_04 : ~halts (TM_from_str "1RB1LF_0RC1RF_0LD0RA_1LE0LG_1RC1LC_0LD1RE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_19871_05 : ~halts (TM_from_str "1RB1LF_0RC1RF_1LD0RD_0LE0LG_0RA0LC_1RC---_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19871_06 : ~halts (TM_from_str "1RB1LF_0RC1RG_0LD0RA_1RE0LF_1LE1LA_1LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LG_0RD0LA_1LE0RF_1RE1RA_1RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G G D [1] [1] [1;0] [1] [0;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19871_07 : ~halts (TM_from_str "1RB1LF_0RC1RG_0LD0RA_1RE1LF_1LE1LA_1LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LG_0RD0LA_1LE1RF_1RE1RA_1RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19871_08 : ~halts (TM_from_str "1RB1LF_0RC1RG_0LD0RA_1RE1LF_1LE1LA_1LG---_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LG_0RD0LA_1LE1RF_1RE1RA_1RG---_1LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19871_09 : ~halts (TM_from_str "1RB1LF_0RC1RG_0LD0RB_1RE---_0LA0LA_1LE1RF_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C E [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=001100 d1a=- *)
Lemma sbc7_19871_10 : ~halts (TM_from_str "1RB1LF_0RC1RG_0LD1RB_1RE0RB_0LA---_1LE1LC_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [0;0;1;1;0;0] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19871_11 : ~halts (TM_from_str "1RB1LF_1LB0LC_1LD1RE_0RC0LG_0RA0LC_0LG---_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RB0RC_1RD1LE_0LC0RG_0LA0RC_0RG---_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19871_12 : ~halts (TM_from_str "1RB1LF_1LB0LC_1LD1RE_0RC0RA_0RA0LC_0LG---_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RB0RC_1RD1LE_0LC0LA_0LA0RC_0RG---_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19871_13 : ~halts (TM_from_str "1RB1LF_1LB1RC_0RD0LD_0LA1RE_0RF0LC_1LD0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RB1LC_0LD0RD_0RA1LE_0LF0RC_1RD0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=110 d1a=- *)
Lemma sbc7_19871_14 : ~halts (TM_from_str "1RB1LF_1LB1RC_0RE0LD_1LC1LA_0RB0RG_1RG---_1LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [0] [0] [0] [0] [1;0;0] [1;1;0] [0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
