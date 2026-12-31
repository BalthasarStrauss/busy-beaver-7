(* SBC7_8279.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8279) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_8279_00 : ~halts (TM_from_str "1RB1LD_1LC1RF_0RA1RD_0LA0RE_1RF0LB_0RG---_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_8279_01 : ~halts (TM_from_str "1RB1LD_1LC1RF_0RA1RD_0LA0RE_1RF0LB_0RG---_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_8279_02 : ~halts (TM_from_str "1RB1LD_1LC1RF_0RA1RD_0LA0RE_1RF0LG_0RG---_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_8279_03 : ~halts (TM_from_str "1RB1LD_1LC1RF_0RC1RD_0LA0RE_1RF0LB_0RG---_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8279_04 : ~halts (TM_from_str "1RB1LD_1LC1RF_0RC1RD_0RA0LE_1RA1LE_0RB0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8279_05 : ~halts (TM_from_str "1RB1LD_1LC1RF_0RD0LD_1RE0LA_0RB0LC_0RG---_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8279_06 : ~halts (TM_from_str "1RB1LD_1LC1RF_0RD0LD_1RE0LA_0RB0LE_0RG---_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_8279_07 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LA1LD_1LE1LG_1LA0LC_0RD0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LF_1RA1RD_1RE1RG_1RA0RC_0LD0LB_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_8279_08 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LD0LC_1LE1LG_0LF0LF_1RE0RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LF_1RD0RC_1RE1RG_0RF0RF_1LE0LA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_8279_09 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LD0LC_1LE1LG_1RB0LF_0RE0RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LF_1RD0RC_1RE1RG_1LB0RF_0LE0LA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_8279_10 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LD0LC_1RE0LB_0LA0RB_0LF0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LF_1RD0RC_1LE0RB_0RA0LB_0RF0LG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_8279_11 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LD0RC_1LE0LB_1LA---_1RG0RB_1LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;0;1] [1;1;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8279_12 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RA1RD_1RE0LD_1LA0RB_0RC0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8279_13 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RB1RD_1RE0LD_1LA0RB_0RC0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_8279_14 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE1LD_0LB0LG_0LB0RA_0RE0RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.
