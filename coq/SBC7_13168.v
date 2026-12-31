(* SBC7_13168.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13168) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13168_00 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0LD_1LA1RF_0LF0RB_0RG1LG_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13168_01 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RA_1RE0LG_1RF0RE_1RG0RB_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E B [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0111 d1a=0111 *)
Lemma sbc7_13168_02 : ~halts (TM_from_str "1RB---_1RC1LE_1LC1LD_1RG1LE_0LF0RG_0LD0LF_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RC1RD_1LG1RE_0RF0LG_0RD0RF_0LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [0;1;0;0] [0;1;1;1] [0;1;0;1] [0;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13168_03 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LD_1LE1RG_0LB0RA_0LB0RC_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13168_04 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE0RE_0LB1RG_0LC0RD_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE0LE_0RB1LG_0RC0LD_0RG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13168_05 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LG_1LE0RG_0LB1LC_0LC0RE_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RG_1RE0LG_0RB1RC_0RC0LE_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13168_06 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1LG_1LE0RE_0LB1LA_0LG0RC_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD1RG_1RE0LE_0RB1RA_0RG0LC_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_13168_07 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RG_0LG0LE_0RG0LF_1LE0RA_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [0] [0;1;0] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13168_08 : ~halts (TM_from_str "1RB---_1RC1RC_0LD1LA_1RG1LE_0LG0RF_1LC0RC_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LC_0RD1RA_1LG1RE_0RG0LF_1RC0LC_0LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13168_09 : ~halts (TM_from_str "1RB---_1RC1RD_0RD0LD_1LE1RF_0LB0RC_0RE0RG_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13168_10 : ~halts (TM_from_str "1RB---_1RC1RD_0RD0LD_1LE1RF_0LB0RC_0RE1RG_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13168_11 : ~halts (TM_from_str "1RB---_1RC1RD_0RD0LE_1LE0LG_0LB0RF_0RC0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13168_12 : ~halts (TM_from_str "1RB---_1RC1RE_0RD0LE_1LE0RF_0LF0RA_1LB0LG_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F B [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13168_13 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0LC_1RE1LD_1RA0LF_0RA0RG_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13168_14 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0RA_0LE1LD_1RA1LD_0RB0RG_1LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
