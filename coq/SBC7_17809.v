(* SBC7_17809.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17809) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17809_00 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1LB1LG_0LF0LA_0RA0LD_1RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1RB1RG_0RF0RA_0LA0RD_1LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17809_01 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1LB1RG_0LF0LA_0RA1RC_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1RB1LG_0RF0RA_0LA1LC_0RG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17809_02 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB1RF_0LF0LC_1RB0LB_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB1LF_0RF0RC_1LB0RB_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17809_03 : ~halts (TM_from_str "1RB---_0RC1LE_1LB1RD_0RE0RC_1LF0LA_1LB0LG_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RB1LD_0LE0LC_1RF0RA_1RB0RG_0RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17809_04 : ~halts (TM_from_str "1RB---_0RC1LE_1LD0RA_1RB0LF_1LF1RE_1LG1LD_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD0LA_1LB0RF_1RF1LE_1RG1RD_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=101 d1=111 d1a=11 *)
Lemma sbc7_17809_05 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RC_1LE1LB_0LF0LD_1LG0RG_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LC_1RE1RB_0RF0RD_1RG0LG_1LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1;1] [1] [1;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0010 d1a=1 *)
Lemma sbc7_17809_06 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_1LB1LE_0LF0LA_0RG0LD_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LF_1RB1RE_0RF0RA_0LG0RD_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B F [0] [1] [1;0] [1] [0;0;1;1] [0;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_17809_07 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RG_1LB1LE_0LF0LA_0RC1LD_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD1LG_1RB1RE_0RF0RA_0LC1RD_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17809_08 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0LE_0LE1RB_0RA1LF_0LG0LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0RE_0RE1LB_0LA1RF_0RG0RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17809_09 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0LG_0LE1RB_0RA1LF_0LG0LA_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0RG_0RE1LB_0LA1RF_0RG0RA_0LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17809_10 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0LG_0LE1RB_1RA1LF_0LG0LA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0RG_0RE1LB_1LA1RF_0RG0RA_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17809_11 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RF_0LE0LD_1LB1LC_0LA1RB_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LF_0RE0RD_1RB1RC_0RA1LB_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17809_12 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_0RA0RD_0LG0LC_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_0LA0LD_0RG0RC_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17809_13 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LG_0RF0RA_0LA1LD_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RG_0LF0LA_0RA1RD_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17809_14 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RB_0LE0RG_1LA1LF_0LG0RB_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LB_0RE0LG_1RA1RF_0RG0LB_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
