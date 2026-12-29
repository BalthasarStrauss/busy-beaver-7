(* SBC7_7794.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7794) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_7794_00 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RB0LD_1LE1LC_1LF1LB_1RG0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1LB0RD_1RE1RC_1RF1RB_1LG0RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_7794_01 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RB0LD_1LE1LC_1RB1LB_1RG0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1LB0RD_1RE1RC_1LB1RB_1LG0RA_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_7794_02 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RB0LD_1LE1LC_1RB1LB_1RG0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1LB0RD_1RE1RC_1LB1RB_1LG0RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_7794_03 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RB0LD_1LE1LC_1RB1LB_1RG0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1LB0RD_1RE1RC_1LB1RB_1LG0RE_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7794_04 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RB1LD_0LE0RA_1LF---_1LG0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1LB1RD_0RE0LA_1RF---_1RG0LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7794_05 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RB1LD_0LE0RC_1LF---_1LG0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1LB1RD_0RE0LC_1RF---_1RG0LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7794_06 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RB1LD_0LE0RG_1LF---_1LG0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1LB1RD_0RE0LG_1RF---_1RG0LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7794_07 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RB1LD_0LE1RE_1LF---_1LG0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1LB1RD_0RE1LE_1RF---_1RG0LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7794_08 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RC0LD_1LE1LA_1LC0RG_1RE---_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7794_09 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RC0LD_1LE1LA_1RD0RG_1RE---_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7794_10 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RD0LD_1LE0RG_0RF0RC_1RG0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_7794_11 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RD0RD_0RB0LE_1RC1LA_1RG---_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_7794_12 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RE0LD_1LE0LA_0LF0RE_1RA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1LE0RD_1RE0RA_0RF0LE_1LA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_7794_13 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RF0LD_1LE---_1RB0LF_1LG0RA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1LF0RD_1RE---_1LB0RF_1RG0LA_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_7794_14 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RF0LD_1LE---_1RB0LF_1LG0RA_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1LF0RD_1RE---_1LB0RF_1RG0LA_1RE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
