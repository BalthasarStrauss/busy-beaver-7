(* SBC7_13159.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13159) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13159_00 : ~halts (TM_from_str "1RB---_1LC1LF_0LF1LD_0RE0RE_0RG0LB_1RG1RD_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A E [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13159_01 : ~halts (TM_from_str "1RB---_1LC1LF_0LF1RD_1LB0RE_0LD1RG_0LG0LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RF1LD_1RB0LE_0RD1LG_0RG0RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13159_02 : ~halts (TM_from_str "1RB---_1LC1LF_0RB0LD_0LE0RF_0RF0LB_1RG0LA_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0LB0RD_0RE0LF_0LF0RB_1LG0RA_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13159_03 : ~halts (TM_from_str "1RB---_1LC1LF_1RB1RD_1LB0RE_0LD1RG_0LG0LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1LB1LD_1RB0LE_0RD1LG_0RG0RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13159_04 : ~halts (TM_from_str "1RB---_1LC1LF_1RB1RD_1LB0RE_0LD1RG_0LG0LC_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1LB1LD_1RB0LE_0RD1LG_0RG0RC_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13159_05 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LC_0RE1RA_0LB1RA_0RE0RG_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13159_06 : ~halts (TM_from_str "1RB---_1LC1LF_1RE0LD_1LC1RF_0LD0RA_0RG1RC_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13159_07 : ~halts (TM_from_str "1RB---_1LC1LG_0LD0RC_1RE1LF_0RB0LC_0LE0LA_0RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RD0LC_1LE1RF_0LB0RC_0RE0RA_0LG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13159_08 : ~halts (TM_from_str "1RB---_1LC1LG_0RF0LD_1LE0RC_1RF1LG_0LD0RA_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13159_09 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_1LF0RE_1RD1LE_0LA1LB_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1LD0RB_1RF0LE_1LD1RE_0RA1RB_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13159_10 : ~halts (TM_from_str "1RB---_1LC1RA_0LB0LD_1RE1LD_1RF1RG_1RC0RE_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G C [1] [1] [1;1;1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13159_11 : ~halts (TM_from_str "1RB---_1LC1RA_0RB0RD_1RD1RE_1RF0RC_0LG0LF_0LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13159_12 : ~halts (TM_from_str "1RB---_1LC1RB_1LF1RD_0RB1LE_1RB0LC_1RC0LG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RF1LD_0LB1RE_1LB0RC_1LC0RG_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13159_13 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LB_0RA1RE_1RF1RG_1LC0RE_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13159_14 : ~halts (TM_from_str "1RB---_1LC1RC_0RE1RD_0LE0RB_0RG0LF_1LG1LD_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LC_0LE1LD_0RE0LB_0LG0RF_1RG1RD_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F D [0] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
