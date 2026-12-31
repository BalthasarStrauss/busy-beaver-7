(* SBC7_14146.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14146) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14146_00 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RB_1RE0LG_0RF0LE_1LC1RA_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14146_01 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RB_1RE0LG_0RF1LC_1LC1RA_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14146_02 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RB_1RE0LG_0RF1LC_1LC1RA_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14146_03 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RD_1RE0LA_0LE1RF_0RG0LE_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14146_04 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RD_1RE0LA_1LE1RF_0RG0LE_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14146_05 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RD_1RE0LG_0RF0LE_1LC1RA_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14146_06 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RD_1RE0LG_0RF1LC_1LC1RA_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14146_07 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RD_1RE0LG_0RF1LC_1LC1RA_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14146_08 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RD_1RE1LG_0RF0LE_1LC1RA_1RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14146_09 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RG_1RE0LG_1LA---_1RB1LC_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0RD0LG_1LE0RG_1RA---_1LB1RC_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110100 d1=110000 d1a=1 *)
Lemma sbc7_14146_10 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RG_1RE1LC_1LE0LA_1RC1LC_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0RD0LG_1LE1RC_1RE0RA_1LC1RC_1LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;1;0;0;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14146_11 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RG_1RE1LD_1RF1LG_1LD1LB_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0RD0LG_1LE1RD_1LF1RG_1RD1RB_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14146_12 : ~halts (TM_from_str "1RB0LF_0RC---_0LD1RE_1RE1LF_0RF1LA_1LG0RC_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0RD1LE_1LE1RF_0LF1RA_1RG0LC_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14146_13 : ~halts (TM_from_str "1RB0LF_0RC---_0LD1RF_1RE0LD_1LA1LD_0RG1RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14146_14 : ~halts (TM_from_str "1RB0LF_0RC---_0LD1RF_1RE1RA_1LA1LA_0RG1LD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
