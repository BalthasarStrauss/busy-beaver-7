(* SBC7_17236.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17236) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_17236_00 : ~halts (TM_from_str "1RB1RG_0LC0LE_1LE0RD_1RE---_0RF1LG_0RG1RA_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RE_1RE0LD_1LE---_0LF1RG_0LG1LA_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=011101 d1=011111 d1a=- *)
Lemma sbc7_17236_01 : ~halts (TM_from_str "1RB1RG_0LC0LE_1RF1LD_1LA0LF_1RD0RB_0RE1LC_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17236_02 : ~halts (TM_from_str "1RB1RG_0LC0LE_1RF1LD_1LE0RA_0LC1LB_1RC---_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RE_1LF1RD_1RE0LA_0RC1RB_1LC---_0LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17236_03 : ~halts (TM_from_str "1RB1RG_0LC0LF_0RD1RD_0RE0LD_1LF1RA_0LA0RC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17236_04 : ~halts (TM_from_str "1RB1RG_0LC0LF_1LA0RD_0RE---_1LC1RF_0RC1RD_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17236_05 : ~halts (TM_from_str "1RB1RG_0LC0LF_1LA0RD_0RE---_1LC1RF_0RC1RG_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_17236_06 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RD1LB_0RE0RF_1LB1RC_0RA0LF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_17236_07 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RD1LB_0RE0RF_1LB1RC_0RA0LF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_17236_08 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RD1LB_0RE0RF_1LB1RC_0RA0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=1101 d1a=1101 *)
Lemma sbc7_17236_09 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RD1LB_0RE0RF_1LB1RC_0RA1LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [1] [0] [0;1] [0] [0;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_17236_10 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RE1LD_0LB0LF_0RA---_0RG0RC_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RF_1LE1RD_0RB0RF_0LA---_0LG0LC_1RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010111 d1=011011 d1a=- *)
Lemma sbc7_17236_11 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RG0LD_1RE0RA_1LF---_1LB1LF_0RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RF_1LG0RD_1LE0LA_1RF---_1RB1RF_0LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D F [1] [0] [0;0;1] [0] [0;1;0;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17236_12 : ~halts (TM_from_str "1RB1RG_0LC0LG_0LA0RD_1RE---_0RF1RE_1LC1LB_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RG_0RA0LD_1LE---_0LF1LE_1RC1RB_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17236_13 : ~halts (TM_from_str "1RB1RG_0LC0LG_0RE0RD_1RE---_1RF0RB_0LA1RC_1LB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17236_14 : ~halts (TM_from_str "1RB1RG_0LC0LG_1LF1RD_0RE0RA_1LC1RA_0LA0LD_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [0] [1] [0] [1;1;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;1;0] 15000%N. Qed.
