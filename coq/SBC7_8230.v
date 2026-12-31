(* SBC7_8230.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8230) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=110010 d1a=11 *)
Lemma sbc7_8230_00 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LB0RD_1LE0RF_1LF---_0LA1RB_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_1RB0LD_1RE0LF_1RF---_0RA1LB_1RF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_8230_01 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LB0RD_1LE0RF_1LF0LE_0LA1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_1RB0LD_1RE0LF_1RF0RE_0RA1LB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8230_02 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LB0RD_1LE0RF_1LF0LE_0LA1RB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_1RB0LD_1RE0LF_1RF0RE_0RA1LB_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8230_03 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LB0RD_1LE0RF_1LF0LE_0LA1RB_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_1RB0LD_1RE0LF_1RF0RE_0RA1LB_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_8230_04 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LB0RD_1LE0RF_1LF0LG_0LA1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_1RB0LD_1RE0LF_1RF0RG_0RA1LB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8230_05 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LB0RD_1LE1RB_0LF---_0LA0LE_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_1RB0LD_1RE1LB_0RF---_0RA0RE_0RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8230_06 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LB0RD_1LE1RB_0LF0RA_0LA0LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_1RB0LD_1RE1LB_0RF0LA_0RA0RE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8230_07 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LB0RD_1LE1RB_0LF0RA_0LA0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_1RB0LD_1RE1LB_0RF0LA_0RA0RE_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8230_08 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LB0RD_1LE1RB_0LF1LC_0LA0LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_1RB0LD_1RE1LB_0RF1RC_0RA0RE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8230_09 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LB0RD_1LE1RB_0LF1LC_0LA0LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_1RB0LD_1RE1LB_0RF1RC_0RA0RE_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_8230_10 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LB0RD_1LE1RB_1LF---_0LA0LE_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_1RB0LD_1RE1LB_1RF---_0RA0RE_0RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8230_11 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LD---_0RE1LD_0RA0LF_1LA0RG_1RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8230_12 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LD0RE_0LA0RB_1LF0LC_1RF0RD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8230_13 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LD1RE_0LA0LD_0RF0LB_1RC0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8230_14 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LD1RE_0LA0LD_0RF0LB_1RC0RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
