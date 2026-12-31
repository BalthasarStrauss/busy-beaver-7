(* SBC7_13013.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13013) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_13013_00 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0LF_1RE1RA_0LF1RA_1LG1RF_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A C [0] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13013_01 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0RD_1LE0LF_1RD1LG_0RA1RE_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RA0LD_1RE0RF_1LD1RG_0LA1LE_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13013_02 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RE_0LE0RA_1RB0LF_0RC1LG_0RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_13013_03 : ~halts (TM_from_str "1RB---_0RC0RD_1RD0LD_0LE0RB_1LF1LA_1LG1LD_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1LD0RD_0RE0LB_1RF1RA_1RG1RD_1RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E D [0] [0] [0] [0] [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_13013_04 : ~halts (TM_from_str "1RB---_0RC0RD_1RD0RA_1RE1LF_0LD0LG_0RE1LD_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [0] [0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;1;0;1] [0;1;1] [1;0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13013_05 : ~halts (TM_from_str "1RB---_0RC0RE_0RD1LE_1LA0RG_1LF0RD_0LC0LG_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_0LD1RE_1RA0LG_1RF0LD_0RC0RG_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13013_06 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0LG_0LE1RA_1RB1RF_1LG0LB_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13013_07 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1LD_1LE0RB_1RB0LC_1RE0RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_13013_08 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RF_0LE1RB_1RG0LF_0RG0LF_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G C [0] [0] [1;0;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13013_09 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RG_0RE0RA_0RC1LF_0LG1RD_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13013_10 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LC1RA_1LC1RD_1RG0RG_0LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13013_11 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LE1RA_1LC1RE_1RB0RG_1LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13013_12 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LE1RA_1LC1RE_1RG0RG_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13013_13 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LE1RA_1LC1RE_1RG0RG_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13013_14 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LE1RA_1LC1RE_1RG0RG_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
