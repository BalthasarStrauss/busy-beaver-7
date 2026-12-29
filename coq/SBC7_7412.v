(* SBC7_7412.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7412) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7412_00 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD---_0LE0LA_1RF0LG_0RG0RF_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7412_01 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD---_0LE0LE_1RF0LG_0RG0RF_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7412_02 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD---_0LE0LE_1RF0LG_1RG0RF_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_7412_03 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD---_0LE0RD_1RF0LG_0RG0RD_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7412_04 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD---_0LE1LB_1RF0LG_0RG0RF_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7412_05 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD0LG_1RE1RB_1LF0RD_---0LA_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LE_1RD0RG_1LE1LB_1RF0LD_---0RA_0RF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7412_06 : ~halts (TM_from_str "1RB1LC_0LA1RE_1RA0LD_1RA1LD_0RF0RG_1RC1RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7412_07 : ~halts (TM_from_str "1RB1LC_0LA1RE_1RD0LG_1RB1LD_1RF0RF_1RC1RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7412_08 : ~halts (TM_from_str "1RB1LC_0LA1RE_1RD0LG_1RB1LD_1RF0RF_1RC1RE_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7412_09 : ~halts (TM_from_str "1RB1LC_0LA1RE_1RD0LG_1RB1LD_1RF0RF_1RC1RE_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7412_10 : ~halts (TM_from_str "1RB1LC_0LA1RE_1RD1LB_---1RE_0RB1RF_0RG0LE_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7412_11 : ~halts (TM_from_str "1RB1LC_0LA1RE_1RD1LB_---1RE_0RB1RF_1LC0RG_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7412_12 : ~halts (TM_from_str "1RB1LC_0LA1RE_1RD1LB_---1RE_0RB1RF_1LE0RG_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7412_13 : ~halts (TM_from_str "1RB1LC_0LA1RF_0LD1LG_1RE---_0RB1LG_0RD0LE_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LF_0RD1RG_1LE---_0LB1RG_0LD0RE_0RF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7412_14 : ~halts (TM_from_str "1RB1LC_0LA1RF_0LD1LG_1RE---_0RB1LG_0RD0LE_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LF_0RD1RG_1LE---_0LB1RG_0LD0RE_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
