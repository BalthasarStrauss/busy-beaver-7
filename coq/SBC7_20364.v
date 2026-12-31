(* SBC7_20364.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20364) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20364_00 : ~halts (TM_from_str "1RB1RG_0RC0LF_1LD1LA_0RE1LE_0LB1LF_0LA0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RF_1RD1RA_0LE1RE_0RB1RF_0RA0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20364_01 : ~halts (TM_from_str "1RB1RG_0RC0LF_1LD1RA_0RE0LE_0RC1LF_0LA0RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_20364_02 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD1RA_1RE0RD_1RF0RF_1LC1LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20364_03 : ~halts (TM_from_str "1RB1RG_0RC0LG_0LD1RF_1LE---_0RB0LF_1RB0LA_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20364_04 : ~halts (TM_from_str "1RB1RG_0RC0LG_0RD0RB_1LD1LE_0LF0LB_0LA0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RG_0LD0LB_1RD1RE_0RF0RB_0RA0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20364_05 : ~halts (TM_from_str "1RB1RG_0RC0LG_1LD1RA_0RE---_0RC1LF_0LA0LE_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20364_06 : ~halts (TM_from_str "1RB1RG_0RC0LG_1LD1RA_0RE0LE_0RC1LF_0LA---_0LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20364_07 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD1RF_1LE1RD_1RC0LD_1RB---_0LE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20364_08 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD1RF_1LE1RD_1RC0LD_1RB---_0LG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20364_09 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD1RF_1RC0LE_1LD1RE_1RB---_0LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20364_10 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD1RF_1RC0LE_1LD1RE_1RB---_0LG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20364_11 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD1RF_1RC0LE_1LD1RE_1RB---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20364_12 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1LE_1LE1LF_1RB0RF_---0LG_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD1RE_1RE1RF_1LB0LF_---0RG_0RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20364_13 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1LE_1LE1LF_1RB1RF_---0LG_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD1RE_1RE1RF_1LB1LF_---0RG_1LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_20364_14 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1RE_0LE0RD_1RA0LF_0RG0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [0;1;0] [1] [1;0;1;0;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.
