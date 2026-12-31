(* SBC7_15365.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15365) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15365_00 : ~halts (TM_from_str "1RB1LB_1LC1LG_1RF1LD_1RE0LB_---0RC_1LA0RC_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RG_1LF1RD_1LE0RB_---0LC_1RA0LC_0RG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15365_01 : ~halts (TM_from_str "1RB1LB_1LC1RB_0LD1LD_0LE0LC_0LF0RF_1RG---_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LB_0RD1RD_0RE0RC_0RF0LF_1LG---_0LF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15365_02 : ~halts (TM_from_str "1RB1LB_1LC1RB_1LE0LD_1LE1RF_1RD0LG_0RB---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LB_1RE0RD_1RE1LF_1LD0RG_0LB---_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15365_03 : ~halts (TM_from_str "1RB1LB_1LC1RB_1LF0LD_0RE1RG_0LC1LA_1RD0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LB_1RF0RD_0LE1LG_0RC1RA_1LD0RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15365_04 : ~halts (TM_from_str "1RB1LB_1LC1RC_---0LD_1RE0RF_1LD1RG_0LB1LE_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15365_05 : ~halts (TM_from_str "1RB1LB_1LC1RD_1LF0RD_1RC1LE_1RC0LG_---1LG_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LD_1RF0LD_1LC1RE_1LC0RG_---1RG_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=111011 d1=111111 d1a=- *)
Lemma sbc7_15365_06 : ~halts (TM_from_str "1RB1LB_1LC1RE_---1LD_1LA0RB_1RA0RF_1LF0LG_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [1] [0;1;1] [1] [1;1;1;0;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_15365_07 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LD0LC_1LA0RC_0RF1LE_1RB0RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LE_0RD0RC_1RA0LC_0LF1RE_1LB0LG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;1;0] [0] [0;0;1;1;1;0] [0;1;1;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_15365_08 : ~halts (TM_from_str "1RB1LB_1LC1RE_0RD1LD_1LA0RF_1LG1RC_1RE0LE_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15365_09 : ~halts (TM_from_str "1RB1LB_1LC1RE_1LD0LC_1RA0RE_0RF0LB_1RB1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15365_10 : ~halts (TM_from_str "1RB1LB_1LC1RE_1LE0LD_0RC---_0LF0RG_1LA1LB_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LE_1RE0RD_0LC---_0RF0LG_1RA1RB_0LB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C F [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15365_11 : ~halts (TM_from_str "1RB1LB_1LC1RF_---0LD_1LE0RA_1LA0LG_0LD1LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LF_---0RD_1RE0LA_1RA0RG_0RD1RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=100 d1=101 d1a=- *)
Lemma sbc7_15365_12 : ~halts (TM_from_str "1RB1LB_1LC1RF_1LG0RD_0LE0RD_1LA---_1RC0LG_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LF_1RG0LD_0RE0LD_1RA---_1LC0RG_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B A [0] [1] [1] [1] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15365_13 : ~halts (TM_from_str "1RB1LB_1LC1RG_0LC0RD_1RA0LE_1LF1RC_1LD0LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LG_0RC0LD_1LA0RE_1RF1LC_1RD0RF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15365_14 : ~halts (TM_from_str "1RB1LB_1LC1RG_0LF1RD_---0RE_0RB1RG_0LA0LC_0RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LG_0RF1LD_---0LE_0LB1LG_0RA0RC_0LE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.
