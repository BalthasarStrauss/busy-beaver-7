(* SBC7_13127.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13127) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_13127_00 : ~halts (TM_from_str "1RB---_0LC0RG_0LF0RD_0RE1LB_1LB1RF_1RA0LD_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E B [0] [0] [1;0;0] [0] [0;0;1;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13127_01 : ~halts (TM_from_str "1RB---_0LC0RG_1LA1RD_1LE0RC_1RF0LD_0LD0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13127_02 : ~halts (TM_from_str "1RB---_0LC0RG_1LE0RD_1RC1LD_0LA1LF_1LB0LB_0LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RE0LD_1LC1RD_0RA1RF_1RB0RB_0RF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13127_03 : ~halts (TM_from_str "1RB---_0LC0RG_1RD0LD_0RE0LG_1LB1RF_0RB0LG_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13127_04 : ~halts (TM_from_str "1RB---_0LC0RG_1RD0LD_0RE0LG_1LB1RF_0RB1RA_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13127_05 : ~halts (TM_from_str "1RB---_0LC0RG_1RG1LD_0LE1LA_1LF0LB_1LB0RB_0RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1LG1RD_0RE1RA_1RF0RB_1RB0LB_0LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13127_06 : ~halts (TM_from_str "1RB---_0LC1LB_1RC1RD_1RE0RF_1LB0LB_1RD1RG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13127_07 : ~halts (TM_from_str "1RB---_0LC1LC_0LD0RD_1RE1LF_0RF0RG_1LC0LA_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RC_0RD0LD_1LE1RF_0LF0LG_1RC0RA_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13127_08 : ~halts (TM_from_str "1RB---_0LC1LC_0LG0RD_1LE0RE_0LF1LA_1RA1LC_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RC_0RG0LD_1RE0LE_0RF1RA_1LA1RC_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13127_09 : ~halts (TM_from_str "1RB---_0LC1LC_0RF1RD_1LE0RB_1RG1LC_0RG0LD_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13127_10 : ~halts (TM_from_str "1RB---_0LC1LE_0RD0LD_1LE0RG_0LF0RE_1RC1LG_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_0LD0RD_1RE0LG_0RF0LE_1LC1RG_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13127_11 : ~halts (TM_from_str "1RB---_0LC1LE_1LE0RD_1RE1LF_0RF0RB_1LG0LA_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_1RE0LD_1LE1RF_0LF0LB_1RG0RA_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13127_12 : ~halts (TM_from_str "1RB---_0LC1LE_1RG0RD_1LE0RA_0LF0LC_0LG0LE_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_1LG0LD_1RE0LA_0RF0RC_0RG0RE_0LC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13127_13 : ~halts (TM_from_str "1RB---_0LC1LF_0LE0RD_1LC0LB_1RA1LG_0LE0RF_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_0RE0LD_1RC0RB_1LA1RG_0RE0LF_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13127_14 : ~halts (TM_from_str "1RB---_0LC1LF_1RE1LD_0LE1LA_0RF0LB_1LG0RG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_1LE1RD_0RE1RA_0LF0RB_1RG0LG_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
