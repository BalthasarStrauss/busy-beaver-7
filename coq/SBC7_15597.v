(* SBC7_15597.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15597) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15597_00 : ~halts (TM_from_str "1RB1LC_1LA0RA_0RD1LB_1RG1RE_0RF0LC_1LB0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A F D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15597_01 : ~halts (TM_from_str "1RB1LC_1LA0RA_0RD1LG_1RG1RE_0RF0LE_1LB0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A F D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15597_02 : ~halts (TM_from_str "1RB1LC_1LA0RC_0LD1RB_1RE---_1RF1LG_1LE0LB_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_0RD1LB_1LE---_1LF1RG_1RE0RB_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_15597_03 : ~halts (TM_from_str "1RB1LC_1LA0RC_0LD1RE_1LB0LF_1RA0LA_0LG1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_0RD1LE_1RB0RF_1LA0RA_0RG1RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A C F [1] [1] [1;0;1] [1] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_15597_04 : ~halts (TM_from_str "1RB1LC_1LA0RC_0LD1RE_1LB0LF_1RA0LA_1LG0RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_0RD1LE_1RB0RF_1LA0RA_1RG0LC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A C F [1] [1] [1;0;1] [1] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_15597_05 : ~halts (TM_from_str "1RB1LC_1LA0RC_0LD1RE_1LB0LF_1RA0LA_1LG1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_0RD1LE_1RB0RF_1LA0RA_1RG1RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A C F [1] [1] [1;0;1] [1] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15597_06 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD0RD_0LE0RF_0RB1LC_0LE0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_1RD0LD_0RE0LF_0LB1RC_0RE0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15597_07 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD1RE_0LE---_0RF0LG_1LA0RG_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=111 d1=011 d1a=011 *)
Lemma sbc7_15597_08 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RB0LD_1RE1LF_1RC0LF_---1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LC_1LB0RD_1LE1RF_1LC0RF_---1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [1;1;1] [0;1;1] [1;1;1] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_15597_09 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD0LG_1RF1RE_---0RD_1RB0RB_1LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B E [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15597_10 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB---_1LE0LF_1RD1LG_0RA1RE_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_0RB---_1RE0RF_1LD1RG_0LA1LE_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=01011 d1=01111 d1a=011 *)
Lemma sbc7_15597_11 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB0LF_0RE1LA_0RF1RB_1LG1LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_0RB0RF_0LE1RA_0LF1LB_1RG1RC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A D [0] [1] [1] [1] [0;1;0;1;1] [0;1;1;1;1] [1;1;1;0;0] [0;1;1] [0;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=101 d1a=1 *)
Lemma sbc7_15597_12 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB0LF_1RE0LD_1RA1RE_1LG0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_0RB0RF_1LE0RD_1LA1LE_1RG0RA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D C A [0] [1] [1] [1] [0;0;1] [1;0;1] [1;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15597_13 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB1LF_0RE0LF_1LB1RB_1RA1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_0RB1RF_0LE0RF_1RB1LB_1LA1RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1] [1] [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15597_14 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB1LF_0RE1LF_1LB1RB_1RE1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_0RB1RF_0LE1RF_1RB1LB_1LE1RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1] [1] [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;0;1;1] 15000%N. Qed.
