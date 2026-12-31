(* SBC7_14187.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14187) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14187_00 : ~halts (TM_from_str "1RB0LF_0RC1LG_1RD0LG_0RE---_1LF1RA_0LC0LF_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14187_01 : ~halts (TM_from_str "1RB0LF_0RC1RA_0LD1RG_1RE0LD_1LA0RB_1RB1RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14187_02 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LC1LD_0LE0LA_1LF0RG_1LG1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RC1RD_0RE0RA_1RF0LG_1RG1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14187_03 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RA_0LE---_1RF0LF_1RG0LB_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14187_04 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RA_0LE1LA_---1RC_1LG0LD_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LA_0RE1RA_---1LC_1RG0RD_0RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14187_05 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RA_1LE1LG_---1LA_1LG0LE_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LA_1RE1RG_---1RA_1RG0RE_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_14187_06 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RF_1LE0RG_0LA0LD_0LB1RC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LF_1RE0LG_0RA0RD_0RB1LC_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B E [1] [0] [0;1;0] [0] [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14187_07 : ~halts (TM_from_str "1RB0LF_0RC1RB_1RD---_0LE0RF_1LA1RE_1RG0LE_1RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14187_08 : ~halts (TM_from_str "1RB0LF_0RC1RB_1RD---_1LE1RF_0LA0LE_0RG0LB_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14187_09 : ~halts (TM_from_str "1RB0LF_0RC1RB_1RD---_1LE1RF_0LA0LE_0RG0LB_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_14187_10 : ~halts (TM_from_str "1RB0LF_0RC1RB_1RD1LG_0LE0RF_1LA1RE_1RC0LE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14187_11 : ~halts (TM_from_str "1RB0LF_0RC1RD_0LD0RG_1LE0RF_1RE0RA_1LC0LA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_0RD0LG_1RE0LF_1LE0LA_1RC0RA_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14187_12 : ~halts (TM_from_str "1RB0LF_0RC1RD_0LD0RG_1LE0RF_1RE0RA_1LC0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_0RD0LG_1RE0LF_1LE0LA_1RC0RA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14187_13 : ~halts (TM_from_str "1RB0LF_0RC1RD_0LD0RG_1LE0RF_1RE0RA_1LC0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_0RD0LG_1RE0LF_1LE0LA_1RC0RF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14187_14 : ~halts (TM_from_str "1RB0LF_0RC1RD_0LD1RA_0LE---_1RF0RB_1RG0LB_1LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
