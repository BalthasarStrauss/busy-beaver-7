(* SBC7_6822.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6822) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_6822_00 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RF_1LF0LE_0RF0LF_1RA0LC_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F B (@nil Sym) (@nil Sym) [0;0;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_6822_01 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RF_1RG0LE_0LC1LF_0RD0RA_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_6822_02 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RG_1LG1LE_1LG1LF_0LB0LD_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1RD0LG_1RG1RE_1RG1RF_0RB0RD_0LA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6822_03 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RA_1RF0LE_1LC1LC_1RA0RF_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_6822_04 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RF_1RC0LE_1LC0LD_1RA1LA_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LF_1LC0RE_1RC0RD_1LA1RA_0RF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_6822_05 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RF_1RC0LE_1LC0LD_1RA1LA_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LF_1LC0RE_1RC0RD_1LA1RA_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_6822_06 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RF_1RC0LE_1LC0LD_1RA1LA_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LF_1LC0RE_1RC0RD_1LA1RA_1LB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_6822_07 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RF_1RC0LE_1LC0LD_1RA1LA_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LF_1LC0RE_1RC0RD_1LA1RA_1LB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_6822_08 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RF_1RC0LE_1LC0LD_1RA1LA_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LF_1LC0RE_1RC0RD_1LA1RA_1LD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_6822_09 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RF_1RC0LE_1LC0LD_1RA1LA_1RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LF_1LC0RE_1RC0RD_1LA1RA_1LD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6822_10 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RG_1RG0LE_1LD1RF_0RD0RA_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6822_11 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0LD_0RE1LF_1LF1RC_0LC0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6822_12 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0LD_0RE1RF_1LF1RE_0LC1RA_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6822_13 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0LE_0LC1RF_1LC1LE_1RG1RA_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6822_14 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0LE_1RE1LA_1LF0RC_1RG0LF_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.
