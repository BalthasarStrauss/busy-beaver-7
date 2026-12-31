(* SBC7_19613.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19613) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001010 d1a=- *)
Lemma sbc7_19613_00 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RG_0RB0RE_1RC1RD_1LA1LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B A [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19613_01 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA1RA_0RB0RE_1RA1RD_1LB0LG_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_19613_02 : ~halts (TM_from_str "1RB1LD_1RC0LF_0RD0RG_1LE1RB_0LA0LF_1RG1LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19613_03 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LD1RG_1RE1LA_---0RF_0LA0LA_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [1] [0] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19613_04 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA1RE_1LF0RC_0RD0RG_0LA0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C E [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19613_05 : ~halts (TM_from_str "1RB1LD_1RC0LG_0RD1RA_1LE1RB_0LF0LE_0LB0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RG_0LD1LA_1RE1LB_0RF0RE_0RB0RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19613_06 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LA0RE_1LF1LB_0RB0LA_1LE---_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RG_1RA0LE_1RF1RB_0LB0RA_1RE---_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E B D [0] [1] [1] [1] [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_19613_07 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD0RA_1RB1RE_0RB1LF_1RD0LA_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19613_08 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD0RE_1RE1LA_1LD1RF_0RD0RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111 d1=101 d1a=101 *)
Lemma sbc7_19613_09 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD1RE_1LF0RC_0RF0RG_1RD1LA_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G E [1] [0] [1] [0] [1;1;1] [1;0;1] [1;1;1] [1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_19613_10 : ~halts (TM_from_str "1RB1LD_1RC0LG_1RD0LD_1RE0RA_1LF0LC_1LA1LF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RG_1LD0RD_1LE0LA_1RF0RC_1RA1RF_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F D [1] [1] [1;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19613_11 : ~halts (TM_from_str "1RB1LD_1RC0LG_1RD0RE_1RE1LA_1LD1RF_0RD0RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19613_12 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0LD_1RB1LE_0LF0LB_1LG0LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_0RA0RD_1LB1RE_0RF0RB_1RG0RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19613_13 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA---_0RE1LC_0RC1RF_0RG0LD_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A G E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19613_14 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA---_0RE1LC_0RC1RF_0RG0LD_0RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A G E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
