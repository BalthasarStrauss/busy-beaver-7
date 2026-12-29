(* SBC7_6676.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6676) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_6676_00 : ~halts (TM_from_str "1RB0RG_1LC0RA_---1RD_0RF1LE_1LG0LD_1RA1LC_0LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_6676_01 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LA1LD_1RE0LB_0LB0RF_---0RG_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0RA1RD_1LE0RB_0RB0LF_---0LG_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_6676_02 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LA1LD_1RE0LB_0LB1RF_---1LB_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0RA1RD_1LE0RB_0RB1LF_---1RB_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6676_03 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LC0LD_1LE1LF_0RD1LC_1LA---_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0RC0RD_1RE1RF_0LD1RC_1RA---_0RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6676_04 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LC0LD_1LE1RC_1RB0LF_1LD0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0RC0RD_1RE1LC_1LB0RF_1RD0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6676_05 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LC0LD_1LE1RC_1RF0LF_1LD0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0RC0RD_1RE1LC_1LF0RF_1RD0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6676_06 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD0LB_1RE0LD_1RF0RA_0RE0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6676_07 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD0LB_1RE0LD_1RF1RA_0RE0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_6676_08 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD0LC_1LE0LA_1LF0RG_0RE---_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0RD0RC_1RE0RA_1RF0LG_0LE---_1RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_6676_09 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD0RC_1LE0LD_1LF---_1RB1LB_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0RD0LC_1RE0RD_1RF---_1LB1RB_1LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6676_10 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD1LC_1RD1RE_0RF0RA_---0LB_0LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6676_11 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD1LC_1RD1RE_0RF0RA_---0LB_1LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6676_12 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD1LC_1RD1RE_0RF0RA_---0LG_0LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6676_13 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD1LC_1RD1RE_1RF0RA_---0LC_0LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6676_14 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD1LC_1RD1RE_1RF0RA_---0LC_1LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
