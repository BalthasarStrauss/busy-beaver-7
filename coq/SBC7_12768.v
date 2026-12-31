(* SBC7_12768.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12768) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_12768_00 : ~halts (TM_from_str "1RB---_0LC1RF_1RA1LD_1RC0LE_1LB0RA_0RG0RE_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_12768_01 : ~halts (TM_from_str "1RB---_0LC1RF_1RD1LD_0LE0RB_1LB0LF_0RG0RE_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12768_02 : ~halts (TM_from_str "1RB---_0LC1RG_0LD1RC_1RF0RE_1LB0LG_1RA1LE_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12768_03 : ~halts (TM_from_str "1RB---_0LC1RG_1LE1LD_0LE0RB_0RF0LG_1LB1RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12768_04 : ~halts (TM_from_str "1RB---_0LC1RG_1RE0LD_1LB0RA_1RF1RG_1LC1RF_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [1] [1;0;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12768_05 : ~halts (TM_from_str "1RB---_0RC---_0LD1RF_1RE0LB_1LE0LF_0RG0LD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12768_06 : ~halts (TM_from_str "1RB---_0RC---_1LD1RE_0LE0LE_0RG0LF_1RC0LB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12768_07 : ~halts (TM_from_str "1RB---_0RC---_1LD1RE_0LE0LE_0RG0LF_1RC0LF_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12768_08 : ~halts (TM_from_str "1RB---_0RC0LA_0RD0RB_1LD1LE_0LF0LB_0LG0LD_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RA_0LD0LB_1RD1RE_0RF0RB_0RG0RD_1LA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_12768_09 : ~halts (TM_from_str "1RB---_0RC0LB_1LD0RG_0LE0LB_1RD0LF_1RA1LC_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD0LG_0RE0RB_1LD0RF_1LA1RC_0RF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G B C [0] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12768_10 : ~halts (TM_from_str "1RB---_0RC0LB_1LD0RG_1LE0RD_0LA1LF_0LG0LD_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD0LG_1RE0LD_0RA1RF_0RG0RD_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12768_11 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RE_0LE1RB_0RF1LD_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12768_12 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RF_1LE0RF_1RC1RB_1RA1RG_1LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G C [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12768_13 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RG_0LE---_0RF0LB_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12768_14 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RG_0LE0RF_1RF1RC_0RC1LA_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
