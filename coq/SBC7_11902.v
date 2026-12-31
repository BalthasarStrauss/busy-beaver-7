(* SBC7_11902.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11902) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11902_00 : ~halts (TM_from_str "1RB1RF_0LC0RF_1LA1RD_0RE---_0RB1RC_1RG1LB_0LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_11902_01 : ~halts (TM_from_str "1RB1RF_0LC0RF_1LD1RC_---0LE_1LF0LC_1RG1RA_0LF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11902_02 : ~halts (TM_from_str "1RB1RF_0LC0RF_1LE1LD_1LB0RA_1RD0LC_0RD0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11902_03 : ~halts (TM_from_str "1RB1RF_0LC0RF_1LE1LD_1LB0RA_1RD0LG_0RD0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11902_04 : ~halts (TM_from_str "1RB1RF_0LC0RF_1LE1LD_1LB0RA_1RD0LG_0RD0LC_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11902_05 : ~halts (TM_from_str "1RB1RF_0LC0RF_1LE1LD_1LB0RA_1RD0LG_0RD0LC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11902_06 : ~halts (TM_from_str "1RB1RF_0LC0RF_1LE1LD_1LB0RA_1RD0LG_0RD0RD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11902_07 : ~halts (TM_from_str "1RB1RF_0LC0RF_1LE1LD_1LB0RA_1RD1LG_0RD0LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11902_08 : ~halts (TM_from_str "1RB1RF_0LC0RF_1RE1LD_1LB1RE_0RD1LA_---0LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LF_1LE1RD_1RB1LE_0LD1RA_---0RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11902_09 : ~halts (TM_from_str "1RB1RF_0LC0RF_1RE1RD_0LD1LB_0RA---_0RG0LD_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11902_10 : ~halts (TM_from_str "1RB1RF_0LC0RG_---1LD_1RE0LG_1RA1LE_0RD0RA_1RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_11902_11 : ~halts (TM_from_str "1RB1RF_0LC0RG_0LD1LB_1LE0RC_1RA0LC_0RA1RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=011001 d1a=011 *)
Lemma sbc7_11902_12 : ~halts (TM_from_str "1RB1RF_0LC0RG_0LD1LB_1LE0RC_1RA0RC_0RA1RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_11902_13 : ~halts (TM_from_str "1RB1RF_0LC0RG_1LD0RD_0RE0LF_1RC1LA_1LG---_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LG_1RD0LD_0LE0RF_1LC1RA_1RG---_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11902_14 : ~halts (TM_from_str "1RB1RF_0LC0RG_1LD1LC_1RE0LC_---0RA_0RC0LC_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
