(* SBC7_17312.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17312) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17312_00 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_1RE0LB_1RE0RB_1RA1LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17312_01 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE1RD_---1LE_1RF1LC_0RA0LB_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17312_02 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RA0LD_0LE0LB_1RC0LA_0LF0RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17312_03 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RA1LD_0LE0RC_1RA0LA_---1RE_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F G [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17312_04 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RA1LD_1RE0LG_0LB0LF_0LC1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_0LA1RD_1LE0RG_0RB0RF_0RC1RE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17312_05 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RC1LD_0LE---_1RF1LC_0RA0LB_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17312_06 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RD0LC_0LE0RF_1LA0RC_1RE---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17312_07 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RD0LD_0RB0LE_1LA0RD_1RE---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17312_08 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RD0RD_0RB0LE_1LA0LA_1RE---_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_17312_09 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RE0LD_0LE0LB_1RE1RB_1RA0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_17312_10 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RE0LD_0LE0LB_1RE1RB_1RA0LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17312_11 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RE0RD_0RB0LE_1LA0LA_1RE---_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_17312_12 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RF0LD_1LE---_1RF1LG_0LD1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_0LF0RD_1RE---_1LF1RG_0RD1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17312_13 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD0LC_1RE0RG_1LG0RA_0RE---_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17312_14 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD0LD_1LE1LE_1LF0LA_0RB1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RD0RD_1RE1RE_1RF0RA_0LB1RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
