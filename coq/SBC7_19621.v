(* SBC7_19621.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19621) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19621_00 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA1RC_0RE0LA_1RB0LF_0LG---_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA1LC_0LE0RA_1LB0RF_0RG---_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19621_01 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA1RC_0RE0LA_1RB0LF_0LG---_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA1LC_0LE0RA_1LB0RF_0RG---_1RE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19621_02 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LB1LF_1RB0RE_1RF0LG_1LE0LA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RB1RF_1LB0LE_1LF0RG_1RE0RA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [0;1] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;1;0;1] [0;1] [0;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19621_03 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LA---_0LG0RB_0RF1RC_1LD1RG_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_19621_04 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LA0RF_0LA0LE_1LC1RG_1RD0RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B F [1] [1] [0;1] [1] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_19621_05 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LA0RF_1LB0LE_1LC1RA_1RD0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D C [0] [1] [1;0] [1] [0;1;1;1] [0;0;1;1] [1;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_19621_06 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LA0RF_1LB0LE_1LC1RA_1RD1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D C [0] [1] [1;0] [1] [0;1;1;1] [0;0;1;1] [1;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19621_07 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LA1LE_0RG1LC_1LF0RE_0LD---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_0RA1RE_0LG1RC_1RF0LE_0RD---_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19621_08 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA---_0LF0LC_1RF1LD_1LA1RG_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19621_09 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA---_0RE0LD_1LC1RF_0RG0LD_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A G E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19621_10 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA---_0RE1LC_1LC1RF_0RG0LD_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A G E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19621_11 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA---_0RE1LC_1RC1RF_0RG0LD_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A G E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19621_12 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA---_1LF1LE_0RA0LE_1RB0LG_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA---_1RF1RE_0LA0RE_1LB0RG_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19621_13 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA---_1LF1LE_0RA1RB_1RB0LG_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA---_1RF1RE_0LA1LB_1LB0RG_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19621_14 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LC0LA_0LF1RB_0RG---_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RC0RA_0RF1LB_0LG---_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
