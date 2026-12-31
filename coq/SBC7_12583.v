(* SBC7_12583.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12583) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12583_00 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RG_0LE0LE_1RF1LC_1RB0LD_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LG_0RE0RE_1LF1RC_1LB0RD_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12583_01 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LG_1LE1RF_0RC1LA_0LG1LC_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RG_1RE1LF_0LC1RA_0RG1RC_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_12583_02 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RC_1LE0LG_0LG0LF_1LE0LA_0RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12583_03 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0LC_0LE1RG_1RB1LF_0LB1LA_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0RC_0RE1LG_1LB1RF_0RB1RA_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12583_04 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RD_0LE1LA_1RB1LF_0LB1LD_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LD_0RE1RA_1LB1RF_0RB1RD_0RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12583_05 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0LG_1LD1RE_1LG1LF_0RB0LG_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_0LD0RG_1RD1LE_1RG1RF_0LB0RG_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_12583_06 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RE_0LE0RB_1RA0LF_0RG0LF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_12583_07 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE1RD_0LF0RD_1RG1LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12583_08 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LD_0LE1RF_1RG0RF_1LC1RB_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12583_09 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RF_0LE1RB_1RF0LF_0RG0LG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G C [0] [0] [1;0;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12583_10 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1RE1RA_1LC1RE_1RB1RG_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12583_11 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1RE1RA_1LC1RE_1RG0RG_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_12583_12 : ~halts (TM_from_str "1RB---_0RC0RF_1RD1RB_1LE1LB_0LG1LA_0LD0RD_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [1] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12583_13 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RE_0LE0RA_1RB0LF_0RC1LG_0LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12583_14 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RE_0LE1RG_1RB0LF_0RC1LD_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
