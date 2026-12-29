(* SBC7_1221.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1221) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1221_00 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RE1LD_1LE0LB_0RA1LB_1RF0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RF_1LE1RD_1RE0RB_0LA1RB_1LF0LG_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1221_01 : ~halts (TM_from_str "1RB0LB_0LC1LG_---1LD_0LE0LA_1LF0RF_1RG1RB_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RG_---1RD_0RE0RA_1RF0LF_1LG1LB_1RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1221_02 : ~halts (TM_from_str "1RB0LB_0LC1LG_1LD0RD_0RE0LF_1RC1LE_1LA---_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RG_1RD0LD_0LE0RF_1LC1RE_1RA---_0LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_1221_03 : ~halts (TM_from_str "1RB0LB_0LC1LG_1RF0LD_1LE0RC_1LC1LB_0RA0RD_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RG_1LF0RD_1RE0LC_1RC1RB_0LA0LD_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1221_04 : ~halts (TM_from_str "1RB0LB_0LC1LG_1RF1LD_1LE0RB_0LC1RF_0RD0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RG_1LF1RD_1RE0LB_0RC1LF_0LD0RA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1221_05 : ~halts (TM_from_str "1RB0LB_0LC1LG_1RF1LD_1LE0RB_0LC1RF_0RD0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RG_1LF1RD_1RE0LB_0RC1LF_0LD0RA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1221_06 : ~halts (TM_from_str "1RB0LB_0LC1LG_1RF1LD_1LE0RE_0LC0RB_0RD0LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RG_1LF1RD_1RE0LE_0RC0LB_0LD0RA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1221_07 : ~halts (TM_from_str "1RB0LB_0LC1LG_1RF1LD_1LE0RE_0LC1RF_0RD0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RG_1LF1RD_1RE0LE_0RC1LF_0LD0RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1221_08 : ~halts (TM_from_str "1RB0LB_0LC1LG_1RF1LD_1LE0RG_0RA1LB_0RA1RB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RG_1LF1RD_1RE0LG_0LA1RB_0LA1LB_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1221_09 : ~halts (TM_from_str "1RB0LB_0LC1RA_0LD0LD_1RE1LB_0RF---_0RG0RE_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1221_10 : ~halts (TM_from_str "1RB0LB_0LC1RA_0LD0LD_1RE1LB_0RF---_0RG0RE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1221_11 : ~halts (TM_from_str "1RB0LB_0LC1RA_0LD0RB_1RE1LB_0RF---_0RG0RE_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1221_12 : ~halts (TM_from_str "1RB0LB_0LC1RA_0LD0RB_1RE1LB_0RF---_0RG0RE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1221_13 : ~halts (TM_from_str "1RB0LB_0LC1RA_1RB0LD_1RE1LB_0RF---_0RG0RE_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1221_14 : ~halts (TM_from_str "1RB0LB_0LC1RB_1LC1LD_0LE0LA_1LF0RE_0RG---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LB_1RC1RD_0RE0RA_1RF0LE_0LG---_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
