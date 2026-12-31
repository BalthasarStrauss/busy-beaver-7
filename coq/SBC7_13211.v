(* SBC7_13211.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13211) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13211_00 : ~halts (TM_from_str "1RB0LA_1LC1LE_1LA0RD_1RF0LE_1LA1RC_1RC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_13211_01 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RA0LD_0LE0LC_1LF0RC_1LG0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LD_0LA0RD_0RE0RC_1RF0LC_1RG0RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13211_02 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RA0LD_1RE0LE_0RB0LF_0RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13211_03 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RE0LD_1RC1RE_0LA1RF_0RG---_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13211_04 : ~halts (TM_from_str "1RB0LA_1LC1RF_0RF0LD_1RE0LA_0RB---_0RG0LA_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13211_05 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RG_1LE0LD_1LF0LA_0RE0LC_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1RD0LG_1RE0RD_1RF0RA_0LE0RC_0LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13211_06 : ~halts (TM_from_str "1RB0LA_1RC0LE_0LD0RF_0RB1LD_0LF---_1RA0RG_1LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13211_07 : ~halts (TM_from_str "1RB0LB_0LC---_1RD0LD_0RE0LG_1RF0RE_1LA1RD_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13211_08 : ~halts (TM_from_str "1RB0LB_0LC---_1RE0LD_1LC1RD_1RG1RF_1RG0LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13211_09 : ~halts (TM_from_str "1RB0LB_0LC0LF_1RE1LD_1LE0RB_0RA1LG_0RC1RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RF_1LE1RD_1RE0LB_0LA1RG_0LC1LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=8 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13211_10 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LD0LD_0RE1LG_1LB0RF_1LA1LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LD_1RD0RD_0LE1RG_1RB0LF_1RA1RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 8%nat E C F [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13211_11 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_1RF0RC_1LC1LG_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_1LF0LC_1RC1RG_1RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13211_12 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_1RF1LG_1LC0RE_1RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_1LF1RG_1RC0LE_1LG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13211_13 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE1LD_1RE---_1RG0LF_0LB1LA_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE1RD_1LE---_1LG0RF_0RB1RA_1RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_13211_14 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD0LC_1RB1LG_1RF---_0RA1LG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1RD0RC_1LB1RG_1LF---_0LA1RG_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
