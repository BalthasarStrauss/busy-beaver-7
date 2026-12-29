(* SBC7_3691.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3691) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3691_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RD_1LE1RB_0LC1LA_0LA0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LD_1RE1LB_0RC1RA_0RA0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;0;1] [1;1;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3691_01 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RD_1LE1RB_0LC1LA_0LG0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LD_1RE1LB_0RC1RA_0RG0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;0;1] [1;1;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_3691_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RF_0LE---_1RF1LF_0RG0LF_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=110 d1a=- *)
Lemma sbc7_3691_03 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RG_0LA---_1LA1LF_1RB0LA_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LG_0RA---_1RA1RF_1LB0RA_1RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3691_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RG_1LA0LE_0LD0LF_0RB1RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_3691_05 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RG_1LA0LE_0LD0LF_0RB1RD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [0;1;1;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3691_06 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RG_1LA0RE_0LD0RD_0RB0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3691_07 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RG_1LA0RG_0LD0LE_0RB---_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3691_08 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RG_1LA0RG_0LD0LE_0RB---_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3691_09 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RG_1LA1RD_0LD0RD_0RB0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3691_10 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RG_1LE---_0LC1LA_0LA0RA_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LG_1RE---_0RC1RA_0RA0LA_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;0;1] [1;1;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_3691_11 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RG_1RE1LG_1LF---_0LG1LC_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_3691_12 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD---_0RA0RE_0LF0RD_1LG0RF_1RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3691_13 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD---_0RA1LD_0LF0LD_1RG1RF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3691_14 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD---_1LF1LA_1RD0LB_1RG1LF_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
