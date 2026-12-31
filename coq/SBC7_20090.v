(* SBC7_20090.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20090) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20090_00 : ~halts (TM_from_str "1RB1RC_0LC1RG_1RF0LD_0RE1LB_1LB---_0RA0RF_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20090_01 : ~halts (TM_from_str "1RB1RC_0RC---_0LD0RB_1RE0LG_0RF0LE_1LC1RA_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20090_02 : ~halts (TM_from_str "1RB1RC_0RC---_0LD0RB_1RE0LG_0RF1LC_1LC1RA_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20090_03 : ~halts (TM_from_str "1RB1RC_0RC---_0LD0RD_1RE0LG_0RF0LE_1LC1RA_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20090_04 : ~halts (TM_from_str "1RB1RC_0RC---_0LD0RG_1LE1LC_1RF1LD_1RA1RF_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E G F [1] [0] [0;1;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20090_05 : ~halts (TM_from_str "1RB1RC_0RC---_0LD1RG_1LE0RB_0LF1LE_1RB1LE_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20090_06 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0RG_1LE1RF_0LF1LA_1RC0LC_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20090_07 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0RG_1RE0LF_0LF1RG_1LD1RF_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20090_08 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0RG_1RE0LF_1LD1RG_1LD1RE_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20090_09 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0RG_1RE0LF_1LD1RG_1LD1RF_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20090_10 : ~halts (TM_from_str "1RB1RC_0RC---_1LC1RD_0RF0LE_0LA1LE_0RG0RF_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20090_11 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RA_0LE1RD_1RG1RF_1LG0LG_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1RD0LA_0RE1LD_1LG1LF_1RG0RG_1RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20090_12 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RA_1LE1RD_1LB1LF_1LG0LG_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1RD0LA_1RE1LD_1RB1RF_1RG0RG_1RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20090_13 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RC_0RE0LG_1RC1RF_1RD1RB_0LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20090_14 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_0RC0LC_0RD1RG_1RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
