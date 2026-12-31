(* SBC7_13365.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13365) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13365_00 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1RF_0RE1RE_1RA0RD_0LF1LG_1LE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13365_01 : ~halts (TM_from_str "1RB0LC_0LA0LA_0LD1LE_1RE1LF_0RF---_1LG0RC_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RA_0RD1RE_1LE1RF_0LF---_1RG0LC_0RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13365_02 : ~halts (TM_from_str "1RB0LC_0LA0LC_0LD---_1RE1LF_0RF0LB_1LG0RG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RC_0RD---_1LE1RF_0LF0RB_1RG0LG_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13365_03 : ~halts (TM_from_str "1RB0LC_0LA0LC_1LD0RE_1LE0LG_1RF0LC_1LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RC_1RD0LE_1RE0RG_1LF0RC_1RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13365_04 : ~halts (TM_from_str "1RB0LC_0LA0LC_1LD1LB_0RE1LG_1LC1RF_0RD1RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RC_1RD1RB_0LE1RG_1RC1LF_0LD1LE_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13365_05 : ~halts (TM_from_str "1RB0LC_0LA0LD_1LA1RC_1RE1RD_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13365_06 : ~halts (TM_from_str "1RB0LC_0LA0LD_1RD1LG_0RE0RD_1RF---_1LG0RA_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13365_07 : ~halts (TM_from_str "1RB0LC_0LA0LD_1RD1LG_0RE0RD_1RF---_1LG0RA_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13365_08 : ~halts (TM_from_str "1RB0LC_0LA0LE_0RD1LB_1LA1RF_1RC1LC_0RG0LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RE_0LD1RB_1RA1LF_1LC1RC_0LG0RC_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13365_09 : ~halts (TM_from_str "1RB0LC_0LA0LE_0RD1LF_1LA1RF_---1LC_0RG0LG_1RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RE_0LD1RF_1RA1LF_---1RC_0LG0RG_1LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_13365_10 : ~halts (TM_from_str "1RB0LC_0LA0LE_1LD1RF_1RE1LB_1LA1RF_0RD1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RE_1RD1LF_1LE1RB_1RA1LF_0LD1LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B C [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_13365_11 : ~halts (TM_from_str "1RB0LC_0LA0LE_1LD1RF_1RE1LB_1LA1RF_0RD1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RE_1RD1LF_1LE1RB_1RA1LF_0LD1LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B C [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13365_12 : ~halts (TM_from_str "1RB0LC_0LA0LE_1RD0LD_0RE0RG_1RF0RD_0LD0RA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13365_13 : ~halts (TM_from_str "1RB0LC_0LA0LE_1RD1LB_0RE---_0RF0RD_1RG1RC_0LC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_13365_14 : ~halts (TM_from_str "1RB0LC_0LA0LE_1RD1LF_1RE---_0RF0LE_1LB0RG_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RE_1LD1RF_1LE---_0LF0RE_1RB0LG_0RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E F [0] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.
