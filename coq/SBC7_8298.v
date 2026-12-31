(* SBC7_8298.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8298) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=11 d1=10 d1a=- *)
Lemma sbc7_8298_00 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA1RB_0LE1LA_1LF0RF_1RE0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_1RA1LB_0RE1RA_1RF0LF_1LE0RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1] [1;0] [1;1] (@nil Sym) [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=11 d1=10 d1a=- *)
Lemma sbc7_8298_01 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA1RB_0LE1LA_1LF0RF_1RE1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_1RA1LB_0RE1RA_1RF0LF_1LE1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1] [1;0] [1;1] (@nil Sym) [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=11 d1=10 d1a=- *)
Lemma sbc7_8298_02 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA1RB_0LE1LA_1LF0RG_1RE---_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_1RA1LB_0RE1RA_1RF0LG_1LE---_1LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1] [1;0] [1;1] (@nil Sym) [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8298_03 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LB---_0LE1LD_1RE1RF_1RB0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8298_04 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LB---_1LE0LA_1RF1LE_1RB1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8298_05 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LB---_1RE0LA_1RF1LE_1RB1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8298_06 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LB0LF_0LE1LG_1RC0LF_0LA0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_1RB0RF_0RE1RG_1LC0RF_0RA0LG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_8298_07 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LB0RE_1LE---_0LF0RC_0LG1LD_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E E C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8298_08 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LB0RF_1LE0LG_1LC0RF_0LA0RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_1RB0LF_1RE0RG_1RC0LF_0RA0LF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8298_09 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LB1LE_1LC0LB_---0RF_1LG1RF_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_1RB1RE_1RC0RB_---0LF_1RG1LF_1RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8298_10 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LD---_1LE0LA_1RF1LE_1RB1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8298_11 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LD---_1RE0LA_1RF1LE_1RB1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8298_12 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LD---_1RG0LE_0RG1RF_1RB0RE_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8298_13 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LD0RF_1RE0LD_0LA0RB_0RE0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8298_14 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LD0RF_1RE0LD_0LA0RB_0RE0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
