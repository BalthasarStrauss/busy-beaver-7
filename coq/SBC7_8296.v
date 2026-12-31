(* SBC7_8296.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8296) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8296_00 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LB---_0LE1LD_1RE1RF_1RB0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8296_01 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LB---_1LE0LA_1RF1LE_0RB1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_8296_02 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LB---_1LE0LA_1RF1LE_1RB1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8296_03 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LB---_1LE0LC_1RF1LA_0LG0RF_0RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0RB---_1RE0RC_1LF1RA_0RG0LF_0LE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8296_04 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LB---_1RE0LA_1RF1LE_0RB1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8296_05 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LB---_1RE0LA_1RF1LE_1RB1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8296_06 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LB---_1RE0LG_1LF1RE_1RB0RG_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8296_07 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LB1RE_0LA1LD_0RF0RG_0RB1RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8296_08 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LB1RE_0LA1LD_0RF0RG_1RB1RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8296_09 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LD---_1LE0LA_1RF1LE_0RB1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8296_10 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LD---_1LE0LA_1RF1LE_1RB1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8296_11 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LD---_1RE0LA_1RF1LE_0RB1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8296_12 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LD---_1RE0LA_1RF1LE_1RB1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_8296_13 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD---_1LE0RF_0LB1RG_0LA1RB_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD---_1RE0LF_0RB1LG_0RA1LB_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_8296_14 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD---_1LE0RF_0LB1RG_0LA1RB_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD---_1RE0LF_0RB1LG_0RA1LB_0RG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1;0;0;1] [0;0;0] 15000%N. Qed.
