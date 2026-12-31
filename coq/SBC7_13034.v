(* SBC7_13034.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13034) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13034_00 : ~halts (TM_from_str "1RB---_1LC1LF_0LA0LD_1RE1LF_0LB1RA_0LG0RF_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RA0RD_1LE1RF_0RB1LA_0RG0LF_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13034_01 : ~halts (TM_from_str "1RB---_1LC1LF_0LA0RD_0LB1RE_0RF0RD_1LG0LA_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RA0LD_0RB1LE_0LF0LD_1RG0RA_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13034_02 : ~halts (TM_from_str "1RB---_1LC1LF_0LA0RD_0LB1RE_0RF0RD_1LG0LA_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RA0LD_0RB1LE_0LF0LD_1RG0RA_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13034_03 : ~halts (TM_from_str "1RB---_1LC1LF_0LF0LD_0RE1LF_0LB1LA_0LG0RF_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RF0RD_0LE1RF_0RB1RA_0RG0LF_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B G B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13034_04 : ~halts (TM_from_str "1RB---_1LC1LF_0LF0RD_1RE1LE_0RB0LC_1RE1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RF0LD_1LE1RE_0LB0RC_1LE1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13034_05 : ~halts (TM_from_str "1RB---_1LC1LF_1LA0RD_1RG0LE_1LB1RF_0RC1RG_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G F [1] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101001 d1a=- *)
Lemma sbc7_13034_06 : ~halts (TM_from_str "1RB---_1LC1LF_1LA1RD_0RF1RE_0LB1LG_1LG0RC_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RA1LD_0LF1LE_0RB1RG_1RG0LC_1RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G E [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13034_07 : ~halts (TM_from_str "1RB---_1LC1LF_1RE0LD_1LC1RF_0LB0RA_0RG1RG_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13034_08 : ~halts (TM_from_str "1RB---_1LC1LG_0LD0RD_1RF1LE_0LF1LA_0RB0LC_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RD0LD_1LF1RE_0RF1RA_0LB0RC_0LE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13034_09 : ~halts (TM_from_str "1RB---_1LC1LG_0RD0LB_1RE1LD_1LF0RD_1LA1LB_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0LD0RB_1LE1RD_1RF0LD_1RA1RB_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13034_10 : ~halts (TM_from_str "1RB---_1LC1LG_0RD0LC_1LE0RA_0RF0RC_1RD0LG_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13034_11 : ~halts (TM_from_str "1RB---_1LC1LG_1LB1LD_1RE0LF_1RC1RD_0LG0RD_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RB1RD_1LE0RF_1LC1LD_0RG0LD_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13034_12 : ~halts (TM_from_str "1RB---_1LC1LG_1LE0LD_0RB1RB_0LF0LB_1LA1RD_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RE0RD_0LB1LB_0RF0RB_1RA1LD_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_13034_13 : ~halts (TM_from_str "1RB---_1LC1RA_0LF1RD_0LB0RE_1LC0RF_1RD0LG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D B [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_13034_14 : ~halts (TM_from_str "1RB---_1LC1RA_0RE0RD_0RA1RC_0LF0LC_1LG0RG_0LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.
