(* SBC7_8402.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8402) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8402_00 : ~halts (TM_from_str "1RB1LD_1RC1LE_0RD1LD_0RE0RA_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RE_0LD1RD_0LE0LA_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8402_01 : ~halts (TM_from_str "1RB1LD_1RC1LE_0RD1RA_1RE0RG_0LB0RF_---0LD_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8402_02 : ~halts (TM_from_str "1RB1LD_1RC1LE_0RD1RA_1RE0RG_0LB1RF_---0LB_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8402_03 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA---_0LF0LC_0LC1RF_0LG0RA_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA---_0RF0RC_0RC1LF_0RG0LA_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8402_04 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA---_0LF0RB_0LC1RF_0LG0RA_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA---_0RF0LB_0RC1LF_0RG0LA_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8402_05 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0LC_0LF0LC_---1RF_0LG0RA_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA0RC_0RF0RC_---1LF_0RG0LA_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8402_06 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0RF_1RE0LD_0LA0RB_0RE0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8402_07 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0RF_1RE0LD_0LA0RB_0RE0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8402_08 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0RF_1RE0LD_0LA0RB_0RE1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8402_09 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0RF_1RE0LD_0LA0RB_0RE1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8402_10 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0RF_1RE0LD_0LA0RB_0RE1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_8402_11 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA1LG_1LC0LD_0LF1RE_0LD0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA1RG_1RC0RD_0RF1LE_0RD0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8402_12 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LD0RF_1RE0LD_0LA0RB_0RE1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8402_13 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LD0RF_1RE0LD_0LA0RB_0RE1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_8402_14 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA1RE_0LF0RC_0RD0RG_1LC0RA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
