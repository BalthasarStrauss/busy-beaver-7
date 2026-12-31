(* SBC7_17288.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17288) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17288_00 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_1LE0RA_1LA0RF_---0LC_1LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17288_01 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_1LE1LE_1LA0RF_---0LC_1LE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_17288_02 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_0LD0LE_1LF0LB_1RC0RF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_17288_03 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_0LD0LE_1LF0LB_1RC0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17288_04 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_0LE0LE_0LB1LF_0LA0RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17288_05 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_0LE0LG_1RF1LF_1RC0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17288_06 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_0LE1RC_1RF0LF_1RC0LB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17288_07 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_0LE1RC_1RF0LF_1RC0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_17288_08 : ~halts (TM_from_str "1RB1RG_0RC1RC_0LD0RA_1RE0RB_1LF0LC_1RA0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17288_09 : ~halts (TM_from_str "1RB1RG_0RC1RC_0RD0RB_0RE0LE_1LF0RA_1LC1LA_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17288_10 : ~halts (TM_from_str "1RB1RG_0RC1RC_0RD0RB_0RE0LE_1LF1RA_1LC1LA_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A B C [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_17288_11 : ~halts (TM_from_str "1RB1RG_0RC1RC_1RD1LF_1LE0LA_0LF0LD_0RB1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E C [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17288_12 : ~halts (TM_from_str "1RB1RG_0RC1RD_0LD---_1LE1RF_1RD0LB_1RG0RA_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17288_13 : ~halts (TM_from_str "1RB1RG_0RC1RD_0LD0RA_1LE0RF_1RC0RF_1LC0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LD_0RD0LA_1RE0LF_1LC0LF_1RC0RF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17288_14 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LA0LA_0RE0RB_1RF1LC_0LA---_0LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
