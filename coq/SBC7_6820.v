(* SBC7_6820.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6820) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6820_00 : ~halts (TM_from_str "1RB0RG_1LC1RG_1RE0LD_1LC0LB_1LC0RF_1RA0LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6820_01 : ~halts (TM_from_str "1RB0RG_1LC1RG_1RE0LD_1LC0LB_1LC0RF_1RA0LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6820_02 : ~halts (TM_from_str "1RB0RG_1LC1RG_1RE0LD_1LC0LB_1LC0RF_1RA0LE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6820_03 : ~halts (TM_from_str "1RB0RG_1LC1RG_1RE0LD_1LC0LE_0RC1LF_---1RG_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6820_04 : ~halts (TM_from_str "1RB0RG_1LC1RG_1RE1RD_0RA1LE_0LF0LE_1RG1LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6820_05 : ~halts (TM_from_str "1RB0RG_1RC---_0LD0LD_1LF1RE_0RC0RF_1RA1LC_1RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6820_06 : ~halts (TM_from_str "1RB0RG_1RC---_0LD1RA_1RE0LE_0RF0LC_1LC1RF_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6820_07 : ~halts (TM_from_str "1RB0RG_1RC---_0LD1RF_0LB1LE_0LA1LD_1RA1RA_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6820_08 : ~halts (TM_from_str "1RB0RG_1RC---_0LD1RF_1RC0LE_1LD1LE_1RG1RA_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6820_09 : ~halts (TM_from_str "1RB0RG_1RC---_0RD0LB_0RE0RC_1LE1LF_0LG0LC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_0LD0RB_0LE0LC_1RE1RF_0RG0RC_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6820_10 : ~halts (TM_from_str "1RB0RG_1RC---_0RD0LD_1RE1RA_1LF0LC_1RD0LG_0LE0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_6820_11 : ~halts (TM_from_str "1RB0RG_1RC---_0RD0LE_1LE1LB_1LF0RF_1RA1LG_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_0LD0RE_1RE1RB_1RF0LF_1LA1RG_0RC1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_6820_12 : ~halts (TM_from_str "1RB0RG_1RC---_0RD0LE_1LE1RA_1LF0RF_1RA1LG_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_0LD0RE_1RE1LA_1RF0LF_1LA1RG_0RC1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6820_13 : ~halts (TM_from_str "1RB0RG_1RC---_0RD0LE_1LE1RD_0LF1RA_1RC0LC_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6820_14 : ~halts (TM_from_str "1RB0RG_1RC---_0RD0RB_1RE0LE_1LD0LF_1RG1LF_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
