(* SBC7_15846.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15846) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15846_00 : ~halts (TM_from_str "1RB1LE_0LC0RD_0LA1LA_0LE---_0RF0LA_0RG0LD_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_0RA1RA_0RE---_0LF0RA_0LG0RD_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15846_01 : ~halts (TM_from_str "1RB1LE_0LC0RD_0LA1RD_0RE0LB_1LF0RC_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_0RA1LD_0LE0RB_1RF0LC_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_15846_02 : ~halts (TM_from_str "1RB1LE_0LC0RD_0LE0RD_1LB0RG_1LF---_1RD1RC_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15846_03 : ~halts (TM_from_str "1RB1LE_0LC0RD_0RE0RD_1RC0RB_0LF0LG_1LA0LC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_0LE0LD_1LC0LB_0RF0RG_1RA0RC_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111000 d1=111010 d1a=- *)
Lemma sbc7_15846_04 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LB_0RE---_1LB1RF_0RG0LF_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0RB_0LE---_1RB1LF_0LG0RF_0LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C A [0] [0] [1;0;0] [0] [1;1;1;0;0;0] [1;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111000 d1=111010 d1a=- *)
Lemma sbc7_15846_05 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LB_0RE---_1LB1RF_0RG0LF_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0RB_0LE---_1RB1LF_0LG0RF_0LA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C A [0] [0] [1;0;0] [0] [1;1;1;0;0;0] [1;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111000 d1=111010 d1a=- *)
Lemma sbc7_15846_06 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LB_0RE---_1LB1RF_0RG0LF_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0RB_0LE---_1RB1LF_0LG0RF_0LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C A [0] [0] [1;0;0] [0] [1;1;1;0;0;0] [1;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15846_07 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LB_0RE---_1LB1RF_1RA1LG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0RB_0LE---_1RB1LF_1LA1RG_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15846_08 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LB_0RE---_1LF1RG_0LC0RF_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0RB_0LE---_1RF1LG_0RC0LF_1LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15846_09 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LB_0RE---_1LF1RG_0LC0RF_1RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0RB_0LE---_1RF1LG_0RC0LF_1LA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15846_10 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LB_0RE0RB_1LF0RG_0LC---_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0RB_0LE0LB_1RF0LG_0RC---_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_15846_11 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LB_0RE0RG_1LB1RF_0RB0RA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0RB_0LE0LG_1RB1LF_0LB0LA_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B E [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_15846_12 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LB_0RE1RA_1LB0RF_1LF0RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0RB_0LE1LA_1RB0LF_1RF0LG_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E B [0] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15846_13 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LB_0RE1RG_1LB0RF_0RB1RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0RB_0LE1LG_1RB0LF_0LB1LB_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15846_14 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0LB_1LC0RG_1LF---_0LD0LG_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0RB_1RC0LG_1RF---_0RD0RG_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.
