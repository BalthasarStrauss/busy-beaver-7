(* SBC7_5027.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5027) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5027_00 : ~halts (TM_from_str "1RB0RB_1RC---_0RD1RA_0LE0RF_1RF1LD_0RG0LG_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5027_01 : ~halts (TM_from_str "1RB0RB_1RC---_0RD1RA_0LE0RF_1RF1RG_0RG0LG_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_5027_02 : ~halts (TM_from_str "1RB0RB_1RC---_1LD0RF_1LE0LD_1RC0LF_1LD1RG_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_1RD0LF_1RE0RD_1LC0RF_1RD1LG_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5027_03 : ~halts (TM_from_str "1RB0RB_1RC---_1LD0RF_1RA1LE_0LC0RE_1RG0LE_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_1RD0LF_1LA1RE_0RC0LE_1LG0RE_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5027_04 : ~halts (TM_from_str "1RB0RB_1RC---_1LD0RF_1RA1LE_0LC1RC_1RG0LE_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_1RD0LF_1LA1RE_0RC1LC_1LG0RE_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_5027_05 : ~halts (TM_from_str "1RB0RB_1RC---_1LD0RF_1RG0LE_0LC1LF_0RD0RA_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_5027_06 : ~halts (TM_from_str "1RB0RB_1RC---_1LD0RF_1RG0LE_0LC1LF_0RD0RA_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5027_07 : ~halts (TM_from_str "1RB0RB_1RC---_1LD0RG_1RA1LE_0LC0LF_0RB0LD_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_1RD0LG_1LA1RE_0RC0RF_0LB0RD_1LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_5027_08 : ~halts (TM_from_str "1RB0RB_1RC---_1LD1RF_1RC0LE_1LC0LD_1RG1LG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_1RD1LF_1LC0RE_1RC0RD_1LG1RG_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0100 d1a=0101 *)
Lemma sbc7_5027_09 : ~halts (TM_from_str "1RB0RB_1RC---_1LD1RF_1RC0LE_1LC0LD_1RG1LG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_1RD1LF_1LC0RE_1RC0RD_1LG1RG_1LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5027_10 : ~halts (TM_from_str "1RB0RB_1RC---_1RD1LD_0RE0RA_0LF0LF_1LG0LF_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5027_11 : ~halts (TM_from_str "1RB0RB_1RC---_1RD1LD_0RE0RA_1LD0LF_1LG0LD_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5027_12 : ~halts (TM_from_str "1RB0RB_1RC---_1RD1LD_0RE0RA_1LD0LF_1LG0LF_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_5027_13 : ~halts (TM_from_str "1RB0RB_1RC---_1RD1LD_0RE0RA_1RF1RF_1LG0LF_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5027_14 : ~halts (TM_from_str "1RB0RB_1RC0LA_1RD0RG_1LE0RB_1LF0LE_1RA0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
