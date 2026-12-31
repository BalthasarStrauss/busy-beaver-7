(* SBC7_13164.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13164) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13164_00 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RG_0LA0LE_1LC1LF_0LB0RG_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LG_0RA0RE_1RC1RF_0RB0LG_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13164_01 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RG_0LA0LE_1LC1LF_0LB0RG_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LG_0RA0RE_1RC1RF_0RB0LG_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13164_02 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RG_0LA0LE_1LC1LF_0LB1RC_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LG_0RA0RE_1RC1RF_0RB1LC_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13164_03 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RG_1LA0LE_1LC1LF_0LB0RG_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LG_1RA0RE_1RC1RF_0RB0LG_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13164_04 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RG_1LA0LE_1LC1LF_0LB1RC_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LG_1RA0RE_1RC1RF_0RB1LC_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13164_05 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1LG_0LA0LE_1RB1LF_0LB1LD_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD1RG_0RA0RE_1LB1RF_0RB1RD_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13164_06 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1RC_1RE0LC_0RA1RF_1RG0LE_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_13164_07 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0LE_1LC0RF_1LD0LC_1LA0RG_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1LD0RE_1RC0LF_1RD0RC_1RA0LG_1LD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_13164_08 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RC_0RE1LF_1LC0RA_1LC0LG_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13164_09 : ~halts (TM_from_str "1RB---_1RC0LG_1RD1RE_0RE0LD_1LF1RA_0LC1RD_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13164_10 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LG_0LF1LE_0RC0LD_1LA0RA_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RG_0RF1RE_0LC0RD_1RA0LA_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13164_11 : ~halts (TM_from_str "1RB---_1RC0RB_0RD1RC_1LE1LG_1LF0LD_0LA1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_0LD1LC_1RE1RG_1RF0RD_0RA1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_13164_12 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_1RF1LE_1RD0LC_0LB1RF_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13164_13 : ~halts (TM_from_str "1RB---_1RC0RC_0LD1RF_0RB1LE_0LG1LD_0RB0RG_1LC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_13164_14 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0LG_0LF0LE_1LC0RD_1RA0RE_1LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0RG_0RF0RE_1RC0LD_1LA0LE_1RF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;0;1;0;1] 15000%N. Qed.
