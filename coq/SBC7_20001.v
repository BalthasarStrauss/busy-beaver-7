(* SBC7_20001.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20001) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20001_00 : ~halts (TM_from_str "1RB1RA_0RC0RG_1RD0LE_1RE0RC_1LF1RA_0LC1LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A G [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20001_01 : ~halts (TM_from_str "1RB1RA_0RC1LD_1LD1RF_0LE0RG_0RF0LB_0LA1RD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20001_02 : ~halts (TM_from_str "1RB1RA_0RC1LD_1LD1RF_0LE0RG_1RB0LB_0LA1RD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20001_03 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA0RG_0LF0LF_0RD0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20001_04 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA1RG_0LF0RB_0RD0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_20001_05 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_0LA1RG_0LF0RB_0RD0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [0] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_20001_06 : ~halts (TM_from_str "1RB1RA_0RC1LE_1RD0LB_1LB0LA_0LB1LF_0LC0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1RE_1LD0RB_1RB0RA_0RB1RF_0RC0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_20001_07 : ~halts (TM_from_str "1RB1RA_0RC1LE_1RD0LB_1LB0LA_0LB1LF_0LC1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1RE_1LD0RB_1RB0RA_0RB1RF_0RC1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_20001_08 : ~halts (TM_from_str "1RB1RA_0RC1LG_1LD0RG_0LE0LB_1LF1LC_0LA---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1RG_1RD0LG_0RE0RB_1RF1RC_0RA---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C B [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_20001_09 : ~halts (TM_from_str "1RB1RA_0RC1LG_1LD0RG_0LE0LB_1LF1LC_0RB---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1RG_1RD0LG_0RE0RB_1RF1RC_0LB---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C B [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=110010 d1=100010 d1a=1 *)
Lemma sbc7_20001_10 : ~halts (TM_from_str "1RB1RA_0RC1RE_1RD1RG_1LE0LF_1RA0LD_1RD1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LE_1LD1LG_1RE0RF_1LA0RD_1LD1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D E [0] [0] [1] [0] [1;1;0;0;1;0] [1;0;0;0;1;0] [1;0;1;1;1;0] [1] [1;1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=1111 d1=1110 d1a=1 *)
Lemma sbc7_20001_11 : ~halts (TM_from_str "1RB1RA_0RC1RF_1RD0LE_1LC0RA_0LF1LG_1LA0LD_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [1] [1] [0] [1] [1;1;1;1] [1;1;1;0] [0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=1111 d1=1110 d1a=1 *)
Lemma sbc7_20001_12 : ~halts (TM_from_str "1RB1RA_0RC1RF_1RD0LE_1LC0RG_0LF1LF_1LA0LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [1] [1] [0] [1] [1;1;1;1] [1;1;1;0] [0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_20001_13 : ~halts (TM_from_str "1RB1RA_0RC1RG_1LD---_1RE1LE_1RA1LF_0LD1RG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=1111 d1=1110 d1a=1 *)
Lemma sbc7_20001_14 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LE_1LC0RA_0LF1LF_1LA0LD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [1] [1] [0] [1] [1;1;1;1] [1;1;1;0] [0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.
