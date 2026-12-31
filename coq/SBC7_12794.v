(* SBC7_12794.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12794) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12794_00 : ~halts (TM_from_str "1RB---_1LC1LD_0RB1LC_1LE0LA_1RF0LB_1LF0RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0LB1RC_1RE0RA_1LF0RB_1RF0LG_1LB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12794_01 : ~halts (TM_from_str "1RB---_1LC1LD_0RF0LD_1LE1RG_1RF0LD_0LD0RA_1LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12794_02 : ~halts (TM_from_str "1RB---_1LC1LD_1LA0RB_0LE0RD_1RF1LG_1RB0LD_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_1RA0LB_0RE0LD_1LF1RG_1LB0RD_0RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12794_03 : ~halts (TM_from_str "1RB---_1LC1LD_1LD1LA_0LE0RD_1RF1LG_0RC0LD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_1RD1RA_0RE0LD_1LF1RG_0LC0RD_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12794_04 : ~halts (TM_from_str "1RB---_1LC1LD_1RE0LD_1LC1RF_0LB0RA_0RG0LD_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12794_05 : ~halts (TM_from_str "1RB---_1LC1LD_1RE0LD_1LC1RF_0LD0RA_0RC0RG_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12794_06 : ~halts (TM_from_str "1RB---_1LC1LD_1RE0LD_1LC1RF_0LD0RA_1LD0RG_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12794_07 : ~halts (TM_from_str "1RB---_1LC1LD_1RE0LD_1LC1RF_1LF0RA_0RC0RG_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12794_08 : ~halts (TM_from_str "1RB---_1LC1LD_1RE0RB_0LC0RE_0RF0LE_1LD1RG_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12794_09 : ~halts (TM_from_str "1RB---_1LC1LD_1RF0RB_1LE1RG_0LC0RF_0RD0LF_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100111 d1=101001 d1a=1 *)
Lemma sbc7_12794_10 : ~halts (TM_from_str "1RB---_1LC1LE_0LD0LB_1RA1RE_0RC1RF_0RD0RG_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B C [0] [1] [1;0;0] [1] [1;0;0;1;1;1] [1;0;1;0;0;1] [1;0;0;1;0;0] [1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12794_11 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0LD_0LB1RD_0LF0RE_1RA0LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RE0RD_0RB1LD_0RF0LE_1LA0RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B F B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12794_12 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0LD_0LC1LE_0LF0RE_1RA0LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RE0RD_0RC1RE_0RF0LE_1LA0RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B F B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12794_13 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0LD_1LE1RG_0LF0RE_1RA0LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RE0RD_1RE1LG_0RF0LE_1LA0RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B F B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12794_14 : ~halts (TM_from_str "1RB---_1LC1LE_0LE1RD_0RB0LC_0RG1LF_0LD1LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RE1LD_0LB0RC_0LG1RF_0RD1RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
