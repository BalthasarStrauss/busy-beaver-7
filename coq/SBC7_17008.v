(* SBC7_17008.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17008) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17008_00 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1RF_0LA0RG_0LF0RD_1LA0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17008_01 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1RF_0LA1LD_0LD---_0RG0LD_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17008_02 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1RF_0LE0RG_1RB0LB_0RD1LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17008_03 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1RG_0LE---_1LA0LF_1LE1LC_0RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD1LG_0RE---_1RA0RF_1RE1RC_0LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B A E [0] [1] [1;0;0] [1] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17008_04 : ~halts (TM_from_str "1RB1RE_0RC0LG_1RD0RC_1LE1RB_---0LF_1LA0LB_1LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011001 d1=011101 d1a=- *)
Lemma sbc7_17008_05 : ~halts (TM_from_str "1RB1RE_0RC0RA_0LD0RF_0LA0LE_1LD0LG_1RA---_1RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;1;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01011 d1=01111 d1a=011 *)
Lemma sbc7_17008_06 : ~halts (TM_from_str "1RB1RE_0RC0RA_0LD1RG_0LA1LF_0RF---_1RG0LC_1LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G C [0] [1] [1] [1] [0;1;0;1;1] [0;1;1;1;1] [1;1;1;0;0] [0;1;1] [0;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17008_07 : ~halts (TM_from_str "1RB1RE_0RC0RA_0RD0LC_0LE---_1LF0LB_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17008_08 : ~halts (TM_from_str "1RB1RE_0RC0RA_0RD0LF_1LD1RE_---1LC_1RB0LG_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_0LD0RF_1RD1LE_---1RC_1LB0RG_1RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101011 d1=101001 d1a=- *)
Lemma sbc7_17008_09 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0LB_1LE0RB_1RF0LC_1RB1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F B [0] [1] [1;1;0] [1] [1;0;1;0;1;1] [1;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17008_10 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0RD_0LA0RE_0LF0LG_1LB1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD0LD_0RA0LE_0RF0RG_1RB1RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17008_11 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0RG_1LA1LD_1LF0RF_1RA0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17008_12 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1LA_1LA1LE_0LG0LF_1RD0LC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD1RA_1RA1RE_0RG0RF_1LD0RC_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17008_13 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1LA_1LA1LE_0LG0LF_1RD0LC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD1RA_1RA1RE_0RG0RF_1LD0RC_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17008_14 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1LA_1LA1LE_1LG0LF_1RD0LC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD1RA_1RA1RE_1RG0RF_1LD0RC_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.
