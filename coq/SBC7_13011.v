(* SBC7_13011.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13011) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13011_00 : ~halts (TM_from_str "1RB---_0RC0LF_0LD0RE_1RE1LA_1LF1LB_0RF0LG_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_0RD0LE_1LE1RA_1RF1RB_0LF0RG_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13011_01 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0LA_1LE0LA_1LF1LC_1LB1LG_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_0LD0RA_1RE0RA_1RF1RC_1RB1RG_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13011_02 : ~halts (TM_from_str "1RB---_0RC0LF_0RD1RE_1LE0LG_1LB0RF_1LD0LA_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_0LD1LE_1RE0RG_1RB0LF_1RD0RA_0RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13011_03 : ~halts (TM_from_str "1RB---_0RC0LF_1LC1LD_0LE0LG_1LA0RA_1LB1RA_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RC1RD_0RE0RG_1RA0LA_1RB1LA_1RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13011_04 : ~halts (TM_from_str "1RB---_0RC0LF_1LC1LD_0LE0LG_1LA0RA_1LD1RA_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RC1RD_0RE0RG_1RA0LA_1RD1LA_1RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13011_05 : ~halts (TM_from_str "1RB---_0RC0LF_1LC1LD_0LE0LG_1LF0RF_1RB1RA_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RC1RD_0RE0RG_1RF0LF_1LB1LA_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13011_06 : ~halts (TM_from_str "1RB---_0RC0LF_1LC1RD_0RA0RE_1LF1RE_0LG0RG_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [1;0;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13011_07 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LE_0LE0RB_1RB1RF_0LG0RA_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RE_0RE0LB_1LB1LF_0RG0LA_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13011_08 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LG_1LE1RF_1RF1LA_0LG1LC_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RG_1RE1LF_1LF1RA_0RG1RC_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13011_09 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RB_0LD1LE_1LF0LA_0RC1LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD1LB_0RD1RE_1RF0RA_0LC1RG_0RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13011_10 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0LF_0LE1RD_1LB1LC_0RA0LD_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0RF_0RE1LD_1RB1RC_0LA0RD_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13011_11 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1LA_0LE0RB_1RB1RF_0LF1LC_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1RA_0RE0LB_1LB1LF_0RF1RC_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13011_12 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1LE_0LE0RB_0RF1LC_0LA0RF_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1RE_0RE0LB_0LF1RC_0RA0LF_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13011_13 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RE_0LE1RB_0RF1LD_0LA0RB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13011_14 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RF_0LE1RD_0LF0LF_1RA1LD_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.
