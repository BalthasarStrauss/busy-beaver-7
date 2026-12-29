(* SBC7_2423.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2423) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_2423_00 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD1LF_1LE0RE_0LB0RE_0LG---_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD1RF_1RE0LE_0RB0LE_0RG---_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D F E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_2423_01 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD1LF_1LE0RE_0LB0RE_0LG---_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD1RF_1RE0LE_0RB0LE_0RG---_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D F E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2423_02 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD1LF_1LE0RE_0LB1RC_0LG---_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD1RF_1RE0LE_0RB1LC_0RG---_0RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2423_03 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD1LF_1LE0RE_0LB1RC_0LG---_0LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD1RF_1RE0LE_0RB1LC_0RG---_0RE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2423_04 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD1LF_1LE0RE_0LB1RC_0LG---_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD1RF_1RE0LE_0RB1LC_0RG---_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2423_05 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD1LF_1LE0RE_0LB1RC_0LG---_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD1RF_1RE0LE_0RB1LC_0RG---_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2423_06 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD1LF_1LE0RE_0LB1RC_0LG---_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD1RF_1RE0LE_0RB1LC_0RG---_1LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2423_07 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD1LG_1LE0RE_0LB1RF_0RD0LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD1RG_1RE0LE_0RB1LF_0LD0RE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2423_08 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD1RE_1LE0RF_0LB---_1RA1RG_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_2423_09 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD1RE_1LE1RF_0LB---_1RA1RG_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2423_10 : ~halts (TM_from_str "1RB0LC_1RC1LA_1LD1RE_1LB0LD_0RF0RG_1RC1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_1RD1LE_1RB0RD_0LF0LG_1LC1RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2423_11 : ~halts (TM_from_str "1RB0LC_1RC1LA_1LD1RF_1RE1LA_1RC0RE_0RA0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2423_12 : ~halts (TM_from_str "1RB0LC_1RC1LA_1LD1RG_1RE1LA_1RG0RF_1RC---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_2423_13 : ~halts (TM_from_str "1RB0LC_1RC1LA_1LD1RG_1RF1RE_---1LB_1RC0RF_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2423_14 : ~halts (TM_from_str "1RB0LC_1RC1LA_1RD0LD_0RE0LD_1LA1RF_0RG---_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
