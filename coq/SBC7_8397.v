(* SBC7_8397.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8397) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_8397_00 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1RF_0LA0LE_1LE1RD_0RB1LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=10 qR=00 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_8397_01 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1RF_0RF0LE_0LA1RD_0RB0LF_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1;0] [0;0] [0;1] [0;0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_8397_02 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD---_0LE0LE_1LA1RF_0RD0RA_1RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8397_03 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD0LD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8397_04 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD0LF_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8397_05 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD0LF_1RE0RA_1LC0RA_1LC0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8397_06 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD0LF_1RE1LE_1LC0RA_1LC0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_8397_07 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD0RB_1RE0LF_1LD1RA_0LE1LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8397_08 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD1RB_1RE0LA_1RF1LE_0LA1LF_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_8397_09 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD1RF_0LA0LE_0LA1LE_0RB---_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_8397_10 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD1RF_0LA0LE_0LA1LE_0RB---_0RC1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_8397_11 : ~halts (TM_from_str "1RB1LD_1RC1LA_0RD0RF_1LE0RF_0LB0LE_0LA1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RA_0LD0LF_1RE0LF_0RB0RE_0RA1LG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_8397_12 : ~halts (TM_from_str "1RB1LD_1RC1LA_0RD1RA_1LE0RF_0LB0LE_0LA0RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RA_0LD1LA_1RE0LF_0RB0RE_0RA0LG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_8397_13 : ~halts (TM_from_str "1RB1LD_1RC1LA_0RD1RA_1LE0RF_0LB0LE_0LA1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RA_0LD1LA_1RE0LF_0RB0RE_0RA1LG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_8397_14 : ~halts (TM_from_str "1RB1LD_1RC1LA_0RD1RA_1LE0RF_0LB0LE_0LA1RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RA_0LD1LA_1RE0LF_0RB0RE_0RA1LG_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.
