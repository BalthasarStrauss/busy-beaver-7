(* SBC7_12649.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12649) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12649_00 : ~halts (TM_from_str "1RB---_0LC1RG_0LF1LD_0RE0LG_1LC1RD_1RD1LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_0RF1RD_0LE0RG_1RC1LD_1LD1RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12649_01 : ~halts (TM_from_str "1RB---_0LC1RG_1LE1LD_0LE0RB_0RF0LE_1LB1RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12649_02 : ~halts (TM_from_str "1RB---_0RC---_1LD1RE_0LE---_0RG0LF_0RC0LB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12649_03 : ~halts (TM_from_str "1RB---_0RC---_1LD1RE_0LE0RF_0RG1RF_1LD0LF_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12649_04 : ~halts (TM_from_str "1RB---_0RC---_1LD1RE_0LE1RG_0RF1LD_0LA0RB_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12649_05 : ~halts (TM_from_str "1RB---_0RC0LA_1LD1LF_0LE0RF_0LG0RB_1RD0LB_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RA_1RD1RF_0RE0LF_0RG0LB_1LD0RB_1RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12649_06 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RE_0LE1RB_0RF1RC_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12649_07 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RF_1LE0RF_1RC1RB_1RA1RG_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G C [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12649_08 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RF_1LE0RF_1RC1RB_1RA1RG_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G C [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12649_09 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RG_1LE0RB_0RF1RB_1RC0LA_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12649_10 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RG_1LE0RB_1RF1RB_0LA0LE_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12649_11 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0RG_1RE0RD_1RA1RF_1LG0RB_0LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_12649_12 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0LA_1RE0RG_1LE0RF_1RD1LG_0LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G F D [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12649_13 : ~halts (TM_from_str "1RB---_0RC0LD_0LD0RG_1RE0LE_1RF0LG_1LB0LG_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12649_14 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0LG_0LE0RA_1RB1LF_0LB1LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD0RG_0RE0LA_1LB1RF_0RB1RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
