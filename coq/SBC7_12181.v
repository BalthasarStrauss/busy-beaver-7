(* SBC7_12181.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12181) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12181_00 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD0RA_0RD0LE_1LB1RD_---0RG_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12181_01 : ~halts (TM_from_str "1RB1RF_1RC1LE_1RD---_1LE1RF_0LB1LE_0RD0RG_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12181_02 : ~halts (TM_from_str "1RB1RF_1RC1LE_1RD0RA_0LE0LB_1LB0RD_---0RG_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_12181_03 : ~halts (TM_from_str "1RB1RF_1RC1LE_1RD0RD_1LE0RC_0LF0RA_0LB1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12181_04 : ~halts (TM_from_str "1RB1RF_1RC1LF_0LD1LE_1RG1LC_0RF---_0RC0RG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12181_05 : ~halts (TM_from_str "1RB1RF_1RC1LF_0RD---_1LE0RE_0LB0RC_0LG1RA_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RF_0LD---_1RE0LE_0RB0LC_0RG1LA_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12181_06 : ~halts (TM_from_str "1RB1RF_1RC1LF_0RD---_1LE1RG_0LB0RC_0LB1RG_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12181_07 : ~halts (TM_from_str "1RB1RF_1RC1LF_0RD0LE_1LE1RG_0LB---_0LC0RD_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RF_0LD0RE_1RE1LG_0RB---_0RC0LD_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101 d1=111 d1a=11 *)
Lemma sbc7_12181_08 : ~halts (TM_from_str "1RB1RF_1RC1LF_1LC0LD_1RE1LD_0LC1RA_0RG0RE_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1] [1;1;1] [1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_12181_09 : ~halts (TM_from_str "1RB1RF_1RC1LF_1LD---_0LA0LE_1LF0RA_1RE0LG_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RF_1RD---_0RA0RE_1RF0LA_1LE0RG_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_12181_10 : ~halts (TM_from_str "1RB1RF_1RC1LF_1LD1LA_1LE0LD_0LA0LG_1RC0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RF_1RD1RA_1RE0RD_0RA0RG_1LC0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12181_11 : ~halts (TM_from_str "1RB1RF_1RC1LF_1RD1LA_0RE0LG_1LA1RC_0RD0LC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_12181_12 : ~halts (TM_from_str "1RB1RF_1RC1LG_0LD1LC_1LF0LE_0RD1LB_1RA0RA_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12181_13 : ~halts (TM_from_str "1RB1RF_1RC1LG_0RD---_0RE0RC_1RF1RB_0LB0LA_0LF0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12181_14 : ~halts (TM_from_str "1RB1RF_1RC1LG_0RD---_0RE0RC_1RF1RB_0LB0LA_0LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
