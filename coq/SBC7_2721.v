(* SBC7_2721.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2721) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2721_00 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RA0RD_0LG1RE_0RF0RE_1LE0RB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111 d1=011 d1a=011 *)
Lemma sbc7_2721_01 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RC1LA_1RE1LF_1RA0LF_---1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LA_0LC1RA_1LE1RF_1LA0RF_---1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [0;1;1] [1;1;1] [0;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2721_02 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LA0RD_0LC1RE_1RF0RF_0RG0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2721_03 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LD0LC_0RE0LF_0RA1LA_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LA_1RD0RC_0LE0RF_0LA1RA_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2721_04 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LF0RD_0LG1RE_0RF0RE_0RB0LE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2721_05 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LF0RD_0LG1RE_0RF0RE_0RB0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2721_06 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LF0RD_0LG1RE_0RF0RE_0RB0RB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2721_07 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LF1RD_1LE0RE_1LF0RB_0LG---_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111 d1=011 d1a=011 *)
Lemma sbc7_2721_08 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RB1LA_1RE1LF_1RA0LF_---1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LA_1LB1RA_1LE1RF_1LA0RF_---1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [0;1;1] [1;1;1] [0;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2721_09 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RB1LD_1RE---_1LG0LF_0LC1LE_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LA_1LB1RD_1LE---_1RG0RF_0RC1RE_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111 d1=011 d1a=- *)
Lemma sbc7_2721_10 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RB1RD_1RG1LE_---1LF_0LB1LD_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LA_1LB1LD_1LG1RE_---1RF_0RB1RD_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_2721_11 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RC0RA_1LE1RE_0RF0LF_1LB1RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2721_12 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RD1LA_0LA1RE_0RD0RF_1RC0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2721_13 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RD1LA_0LA1RE_0RF0RG_0LA0RA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2721_14 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RD1LA_0LA1RE_0RF0RG_0LC0RA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
