(* SBC7_11376.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11376) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11376_00 : ~halts (TM_from_str "1RB1RD_1LC1RE_0RA0LD_0LE0RC_1RF0LA_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11376_01 : ~halts (TM_from_str "1RB1RD_1LC1RE_0RA0LD_0LE1LB_1RF0LA_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11376_02 : ~halts (TM_from_str "1RB1RD_1LC1RE_0RA0LD_0LE1RD_1RF0LA_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11376_03 : ~halts (TM_from_str "1RB1RD_1LC1RE_0RC1LD_1LA0LG_1LF0RE_1RB0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LE_0LC1RD_1RA0RG_1RF0LE_1LB0RC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_11376_04 : ~halts (TM_from_str "1RB1RD_1LC1RE_0RD0LB_---0LE_1LF0RG_1RF1RG_0RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11376_05 : ~halts (TM_from_str "1RB1RD_1LC1RE_0RD0LD_0LE1RD_1RF0LA_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11376_06 : ~halts (TM_from_str "1RB1RD_1LC1RE_0RE0LD_0LE0RC_1RF0LA_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_11376_07 : ~halts (TM_from_str "1RB1RD_1LC1RE_0RE0LD_0LE0RF_1RF0LA_0RG---_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_11376_08 : ~halts (TM_from_str "1RB1RD_1LC1RE_0RE0LD_0LE0RF_1RF0LA_0RG---_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11376_09 : ~halts (TM_from_str "1RB1RD_1LC1RE_0RE0LD_0LE1LB_1RF0LA_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11376_10 : ~halts (TM_from_str "1RB1RD_1LC1RE_0RE0LD_0LE1RD_1RF0LA_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11376_11 : ~halts (TM_from_str "1RB1RD_1LC1RE_0RE0RA_0LE0LA_1RF1LD_0RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=010111 d1=010010 d1a=- *)
Lemma sbc7_11376_12 : ~halts (TM_from_str "1RB1RD_1LC1RE_1LA1LD_0LB1LG_1LC1RF_0RE0RA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat B A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;1;1;1] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_11376_13 : ~halts (TM_from_str "1RB1RD_1LC1RE_1LD0LC_1LA1LG_1LE0RF_1RB0RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LE_1RD0RC_1RA1RG_1RE0LF_1LB0LF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_11376_14 : ~halts (TM_from_str "1RB1RD_1LC1RE_1LD0LC_1LA1LG_1LF0RF_1RB0RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LE_1RD0RC_1RA1RG_1RF0LF_1LB0LF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.
