(* SBC7_7760.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7760) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7760_00 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD1LC_---0LE_0RF1LA_1RG0RD_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7760_01 : ~halts (TM_from_str "1RB1LC_1LA1RG_0LD---_1RE1LF_1LD1RE_1LB0RA_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LG_0RD---_1LE1RF_1RD1LE_1RB0LA_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7760_02 : ~halts (TM_from_str "1RB1LC_1LA1RG_0LD---_1RE1LF_1LD1RE_1LB0RA_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LG_0RD---_1LE1RF_1RD1LE_1RB0LA_1LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7760_03 : ~halts (TM_from_str "1RB1LC_1LA1RG_0LD1LF_0LE0RA_1RF---_0RA0LA_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LG_0RD1RF_0RE0LA_1LF---_0LA0RA_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7760_04 : ~halts (TM_from_str "1RB1LC_1LA1RG_0LD1LF_1LE0RE_0LF---_0RA0LA_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LG_0RD1RF_1RE0LE_0RF---_0LA0RA_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_7760_05 : ~halts (TM_from_str "1RB1LC_1LA1RG_0RC0RD_0RA1LE_0LF---_0LG0RB_1RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7760_06 : ~halts (TM_from_str "1RB1LC_1LA1RG_0RC1LD_0LE0LA_1LF0RA_1RB---_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LG_0LC1RD_0RE0RA_1RF0LA_1LB---_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7760_07 : ~halts (TM_from_str "1RB1LC_1LA1RG_0RC1LD_0LE0LA_1LF0RA_1RE---_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LG_0LC1RD_0RE0RA_1RF0LA_1LE---_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7760_08 : ~halts (TM_from_str "1RB1LC_1LA1RG_0RC1LD_0LE0LA_1LF0RF_0LG---_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LG_0LC1RD_0RE0RA_1RF0LF_0RG---_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7760_09 : ~halts (TM_from_str "1RB1LC_1LA1RG_0RC1LD_0LE0LA_1LF0RF_1RB---_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LG_0LC1RD_0RE0RA_1RF0LF_1LB---_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=100100 d1a=1 *)
Lemma sbc7_7760_10 : ~halts (TM_from_str "1RB1LC_1LA1RG_0RD0RE_0RA0LE_0LF0RA_1LA0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=101 *)
Lemma sbc7_7760_11 : ~halts (TM_from_str "1RB1LC_1LA1RG_0RD1LA_0RA0LE_0LF---_1RD0LC_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1;0;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7760_12 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0LB_1RE1LD_0LG1RF_1RA0RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7760_13 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0LB_1RE1LD_0RF1RF_1RA0RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7760_14 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0LB_1RE1LD_1LD1RF_1RA0RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
