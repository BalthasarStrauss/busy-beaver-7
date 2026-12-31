(* SBC7_13203.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13203) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13203_00 : ~halts (TM_from_str "1RB---_1LC1LD_0RF0RB_0LE0RD_1RA1LF_0LG0LA_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0LF0LB_0RE0LD_1LA1RF_0RG0RA_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13203_01 : ~halts (TM_from_str "1RB---_1LC1LD_1RD1LD_0RE1RF_0RG0LB_0LG0RE_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13203_02 : ~halts (TM_from_str "1RB---_1LC1LD_1RE0LD_1LC1RF_1LF0RA_0RG0RG_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13203_03 : ~halts (TM_from_str "1RB---_1LC1LE_0LA0LD_1LE1RG_0LF0RE_1RA0LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RA0RD_1RE1LG_0RF0LE_1LA0RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B F B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100111 d1=101001 d1a=1 *)
Lemma sbc7_13203_04 : ~halts (TM_from_str "1RB---_1LC1LE_0LD0LB_1RA1RE_0RC1RF_0RD0RG_0RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B C [0] [1] [1;0;0] [1] [1;0;0;1;1;1] [1;0;1;0;0;1] [1;0;0;1;0;0] [1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13203_05 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0LD_0RA1LE_0LF0RE_1RA0LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RE0RD_0LA1RE_0RF0LE_1LA0RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B F B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13203_06 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0LD_0RC1LE_0LF0RE_1RA0LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RE0RD_0LC1RE_0RF0LE_1LA0RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B F B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13203_07 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0LD_1LC1RG_0LF0RE_1RA0LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RE0RD_1RC1LG_0RF0LE_1LA0RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B F B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13203_08 : ~halts (TM_from_str "1RB---_1LC1LF_---0LD_1RE1LG_1RB0LF_0LD0RF_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_---0RD_1LE1RG_1LB0RF_0RD0LF_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_13203_09 : ~halts (TM_from_str "1RB---_1LC1LF_0LF1LD_1RC0RE_0RG0LB_1RG1RD_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13203_10 : ~halts (TM_from_str "1RB---_1LC1LF_0LG1RD_1LB0RE_0LD1RG_0LG0LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RG1LD_1RB0LE_0RD1LG_0RG0RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13203_11 : ~halts (TM_from_str "1RB---_1LC1LF_1LA0LD_0LE0RG_0LB0LB_1LE0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RA0RD_0RE0LG_0RB0RB_1RE0LG_1LF1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=01011 d1=10111 d1a=101 *)
Lemma sbc7_13203_12 : ~halts (TM_from_str "1RB---_1LC1LG_0LE0LD_1LB1LD_0LF0LA_0LG1RB_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RE0RD_1RB1RD_0RF0RA_0RG1LB_1LF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [0;1;0;0] [1] [0;1;0;1;1] [1;0;1;1;1] [0;0;1;0;0] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_13203_13 : ~halts (TM_from_str "1RB---_1LC1LG_0RD1LD_0LE1LA_1LF1LB_1LB0RG_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0LD1RD_0RE1RA_1RF1RB_1RB0LG_0LE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13203_14 : ~halts (TM_from_str "1RB---_1LC1LG_1LE0RD_0LA1RC_1LF1RE_1LD1LG_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RE0LD_0RA1LC_1RF1LE_1RD1RG_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
