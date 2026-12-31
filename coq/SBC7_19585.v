(* SBC7_19585.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19585) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19585_00 : ~halts (TM_from_str "1RB1LD_1LB0RC_1RD1LD_0LE0RA_0LF1LG_1LA0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB0LC_1LD1RD_0RE0LA_0RF1RG_1RA0RE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19585_01 : ~halts (TM_from_str "1RB1LD_1LB0RC_1RD1LD_0LE0RA_0LF1LG_1LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB0LC_1LD1RD_0RE0LA_0RF1RG_1RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19585_02 : ~halts (TM_from_str "1RB1LD_1LB0RC_1RE1LD_0LE1LG_1LA1RF_0RD0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F C [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19585_03 : ~halts (TM_from_str "1RB1LD_1LB1LC_1RA0RD_1RF1LE_0LC0LG_---0RA_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1RC_1LA0LD_1LF1RE_0RC0RG_---0LA_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19585_04 : ~halts (TM_from_str "1RB1LD_1LB1RC_0LE0RD_1LE0RF_0LA0RG_0LA1RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1LC_0RE0LD_1RE0LF_0RA0LG_0RA1LB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19585_05 : ~halts (TM_from_str "1RB1LD_1LB1RC_0LE0RD_1LE1RF_0LA0RG_0RD1LC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1LC_0RE0LD_1RE1LF_0RA0LG_0LD1RC_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011110 d1=011111 d1a=- *)
Lemma sbc7_19585_06 : ~halts (TM_from_str "1RB1LD_1LB1RC_0LE1LA_0LC---_1RD0RF_0RG0RB_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1LC_0RE1RA_0RC---_1LD0LF_0LG0LB_0RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E C [1] [0] [0;1;0] [0] [0;1;1;1;1;0] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_19585_07 : ~halts (TM_from_str "1RB1LD_1LC---_0LD1RC_1LE0LA_1RF1RE_0RG0LE_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19585_08 : ~halts (TM_from_str "1RB1LD_1LC---_0RE0LD_0LE0LC_1RF1LG_0RG1RA_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC---_0LE0RD_0RE0RC_1LF1RG_0LG1LA_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19585_09 : ~halts (TM_from_str "1RB1LD_1LC---_0RF0RA_0LE0RC_1RC0LA_0LA1RG_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19585_10 : ~halts (TM_from_str "1RB1LD_1LC---_0RF0RA_0LE0RC_1RC0LA_0LA1RG_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19585_11 : ~halts (TM_from_str "1RB1LD_1LC---_0RF0RA_0LE0RC_1RC0LA_1LD1RG_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19585_12 : ~halts (TM_from_str "1RB1LD_1LC---_0RF0RA_0LE0RC_1RC0LA_1LD1RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19585_13 : ~halts (TM_from_str "1RB1LD_1LC---_0RF0RA_0LE0RC_1RC0LA_1LD1RG_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19585_14 : ~halts (TM_from_str "1RB1LD_1LC---_0RG1RA_0LF0LE_0RF0LD_1RC1LG_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC---_0LG1LA_0RF0RE_0LF0RD_1LC1RG_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
