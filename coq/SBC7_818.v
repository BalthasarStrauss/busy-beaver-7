(* SBC7_818.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 818) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_818_00 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0RC_1LE1RC_1RA0LB_0LA0LG_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1LD0LC_1RE1LC_1LA0RB_0RA0RG_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_818_01 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0RD_1LF1RE_1RC1RA_0RC1LG_0LE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_818_02 : ~halts (TM_from_str "1RB---_1LC1LF_1RE0LD_0LB0LB_1LG0RF_0RC0LC_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1LE0RD_0RB0RB_1RG0LF_0LC0RC_0LA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_818_03 : ~halts (TM_from_str "1RB---_1LC1LF_1RE0LD_0LB0LB_1RG0RF_0RC0LC_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1LE0RD_0RB0RB_1LG0LF_0LC0RC_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_818_04 : ~halts (TM_from_str "1RB---_1LC1LF_1RE0LD_0LB0LB_1RG0RF_0RC0LC_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1LE0RD_0RB0RB_1LG0LF_0LC0RC_0LA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_818_05 : ~halts (TM_from_str "1RB---_1LC1LF_1RE0LD_1LB1LG_0RG0RF_1LD1RE_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1LE0RD_1RB1RG_0LG0LF_1RD1LE_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_818_06 : ~halts (TM_from_str "1RB---_1LC1LF_1RE1RD_1LB0RC_0LB1RB_1LE1LG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1LE1LD_1RB0LC_0RB1LB_1RE1RG_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_818_07 : ~halts (TM_from_str "1RB---_1LC1LF_1RF0LD_1LE1LA_1LC0RC_0LB0RG_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1LF0RD_1RE1RA_1RC0LC_0RB0LG_1LE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_818_08 : ~halts (TM_from_str "1RB---_1LC1LF_1RG0RD_0RE0LE_1LA1RC_1RE0LB_0LC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_818_09 : ~halts (TM_from_str "1RB---_1LC1LG_0LA0RD_1LF1RE_0RD0LF_0LB0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RA0LD_1RF1LE_0LD0RF_0RB0LC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_818_10 : ~halts (TM_from_str "1RB---_1LC1LG_0LA0RD_1LF1RE_0RD0LF_0LB1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RA0LD_1RF1LE_0LD0RF_0RB1LB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_818_11 : ~halts (TM_from_str "1RB---_1LC1LG_0LA0RD_1LF1RE_0RD0LF_0LB1RB_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RA0LD_1RF1LE_0LD0RF_0RB1LB_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_818_12 : ~halts (TM_from_str "1RB---_1LC1LG_0LA1RD_1RD0RE_1RF0RC_1RG0LB_1LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_818_13 : ~halts (TM_from_str "1RB---_1LC1LG_0LD0RD_1RF1LE_0LC1RG_0RA0LC_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_818_14 : ~halts (TM_from_str "1RB---_1LC1LG_0LD0RD_1RF1LE_0LF1LA_0RB0LC_1RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RD0LD_1LF1RE_0RF1RA_0LB0RC_1LF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
