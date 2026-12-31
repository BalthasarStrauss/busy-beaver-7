(* SBC7_19611.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19611) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19611_00 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD1RA_1LE0RF_0LB0LG_0LA0RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD1LA_1RE0LF_0RB0RG_0RA0LF_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A G [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=11 d1=10 d1a=- *)
Lemma sbc7_19611_01 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA1RB_0LE1LA_1LF0RG_0RE---_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_1RA1LB_0RE1RA_1RF0LG_0LE---_1LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A D [1] [1] [1] [1] [1;1] [1;0] [1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19611_02 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LB---_1LE0LA_1RF0RA_1RB1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19611_03 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LB0RD_1LE1LF_1LB0LE_0RG---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_1RB0LD_1RE1RF_1RB0RE_0LG---_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_19611_04 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LB0RE_1LC0LG_0LA0RF_0LC0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_1RB0LE_1RC0RG_0RA0LF_0RC0LE_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A G [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19611_05 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LB1RE_0LA1LD_0RF0RG_1RB1RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111 d1=101 d1a=101 *)
Lemma sbc7_19611_06 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LB1RE_0LC0LG_1LF1RB_1LA0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_1RB1LE_0RC0RG_1RF1LB_1RA0LG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [1] [0] [1;1;1] [1;0;1] [1;1;1] [1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19611_07 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LB1RF_1LE0LG_1LC0RC_1RC1LE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_1RB1LF_1RE0RG_1RC0LC_1LC1RE_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19611_08 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LD---_1LE0LA_1RF0RA_1RB1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19611_09 : ~halts (TM_from_str "1RB1LD_1RC0LC_0RD0LE_1LE0RF_0LF0LB_0LA0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RC_0LD0RE_1RE0LF_0RF0RB_0RA0LG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19611_10 : ~halts (TM_from_str "1RB1LD_1RC0LC_1LA1RE_0LC0RA_0RB0RF_1RG---_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E G [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19611_11 : ~halts (TM_from_str "1RB1LD_1RC0LC_1LA1RE_0LC1LE_0RB0RF_1RG---_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E G [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19611_12 : ~halts (TM_from_str "1RB1LD_1RC0LC_1LA1RE_1RA0LC_0RB0RF_1RG---_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C G [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_19611_13 : ~halts (TM_from_str "1RB1LD_1RC0LD_0LB---_0RE1LD_0LF1LC_1RF1RG_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F G [1] [0] [1] [0] [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_19611_14 : ~halts (TM_from_str "1RB1LD_1RC0LD_0LB---_1RF1LE_0RB1LA_1RG0RD_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [1] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.
