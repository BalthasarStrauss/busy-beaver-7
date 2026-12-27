(* BEC7_218.v — 9 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 218) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_218_00 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RA0LD_0LE1LB_0RF0LD_0RB---_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LA0RD_0RE1RB_0LF0RD_0LB---_1LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_218_01 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_0RE1RB_1RD0RF_1RA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_0LE1LB_1LD0LF_1LA0LF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_218_02 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD1RC_0LE0LD_1LF1LD_0RA1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD1LC_0RE0RD_1RF1RD_0LA1LB_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_218_03 : ~halts (TM_from_str "1RB1RG_1RC---_1RD1RC_1LE0RC_1RA0LF_0LE1LD_1LG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1LD1LC_1RE0LC_1LA0RF_0RE1RD_1RG1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_218_04 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RB_1LF0LE_0RF0LD_1LE0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD1LB_1RF0RE_0LF0RD_1RE0LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_218_05 : ~halts (TM_from_str "1RB1RG_1RC1LB_0LD0RC_1LG0LE_---1LF_0RA1LF_1RA0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_218_06 : ~halts (TM_from_str "1RB1RG_1RC1LE_1RD1LA_1RE---_1LF0RA_0LF0LC_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RE_1LD1RA_1LE---_1RF0LA_0RF0RC_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=0001 *)
Lemma bec7_218_07 : ~halts (TM_from_str "1RB1RG_1RC1LG_1LD1RE_1LB0LD_1RF0RC_1RB---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RG_1RD1LE_1RB0RD_1LF0LC_1LB---_1RB0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_218_08 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1RC_0LE0LD_1RF1LD_0RA1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD1LC_0RE0RD_1LF1RD_0LA1RC_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
