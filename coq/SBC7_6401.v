(* SBC7_6401.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6401) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6401_00 : ~halts (TM_from_str "1RB0RF_1RC---_0RD0LA_1LE1LB_0LF1RG_1RC1LD_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_0LD0RA_1RE1RB_0RF1LG_1LC1RD_0RG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_6401_01 : ~halts (TM_from_str "1RB0RF_1RC---_0RD0LC_1LE0RF_0LF0LC_0LA0LG_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_0LD0RC_1RE0LF_0RF0RC_0RA0RG_0LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6401_02 : ~halts (TM_from_str "1RB0RF_1RC---_0RD0LE_1LE1LB_0LF1RG_1RC1LD_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_0LD0RE_1RE1RB_0RF1LG_1LC1RD_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_6401_03 : ~halts (TM_from_str "1RB0RF_1RC---_0RD0RB_1RE1RA_0LF0RG_1RB1LG_0LE1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6401_04 : ~halts (TM_from_str "1RB0RF_1RC---_0RD1RA_0LE0RF_1RF0LF_0RG0LF_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6401_05 : ~halts (TM_from_str "1RB0RF_1RC---_0RD1RA_0LE0RF_1RF0LF_0RG1RD_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6401_06 : ~halts (TM_from_str "1RB0RF_1RC---_0RD1RA_0LE0RF_1RF1LD_0RG0LG_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6401_07 : ~halts (TM_from_str "1RB0RF_1RC---_0RD1RA_0LE0RF_1RF1RG_0RG0LG_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6401_08 : ~halts (TM_from_str "1RB0RF_1RC---_0RD1RA_1LE0RG_1RA0RG_1LD1RC_0RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6401_09 : ~halts (TM_from_str "1RB0RF_1RC---_0RD1RF_0LE0RC_1RF1LE_1LG1RA_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6401_10 : ~halts (TM_from_str "1RB0RF_1RC---_0RD1RG_1LE0RF_0LF0LE_0LA0LG_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_0LD1LG_1RE0LF_0RF0RE_0RA0RG_0LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6401_11 : ~halts (TM_from_str "1RB0RF_1RC---_1LC1LD_0LG0RE_0LA1RA_0RC1LB_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RC1RD_0RG0LE_0RA1LA_0LC1RB_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6401_12 : ~halts (TM_from_str "1RB0RF_1RC---_1LC1LD_0LG0RE_0LA1RA_0RC1RA_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RC1RD_0RG0LE_0RA1LA_0LC1LA_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6401_13 : ~halts (TM_from_str "1RB0RF_1RC---_1LC1LD_0LG0RE_1LB1RA_0RC1RA_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RC1RD_0RG0LE_1RB1LA_0LC1LA_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6401_14 : ~halts (TM_from_str "1RB0RF_1RC---_1LC1LD_0LG1RE_1LB1LA_0RC1RA_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RC1RD_0RG1LE_1RB1RA_0LC1LA_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.
