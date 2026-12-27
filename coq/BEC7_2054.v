(* BEC7_2054.v — 9 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2054) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2054_00 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_1RD1RE_1LF1LA_0RE1LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_1LD1LE_1RF1RA_0LE1RE_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2054_01 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0RG_0RE0LD_1LF1RC_1LD1RF_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_0RD0LG_0LE0RD_1RF1LC_1RD1LF_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2054_02 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RB_1LE0LD_1RF1LG_1RD1RF_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LB_1RE0RD_1LF1RG_1LD1LF_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2054_03 : ~halts (TM_from_str "1RB1RG_1RC0RE_0RD---_1LE0RD_0LE0LF_0RA1LG_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LE_0LD---_1RE0LD_0RE0RF_0LA1RG_1RF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2054_04 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LD0LC_1RA0RE_1LC1RE_1LD1RF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_0RD0RC_1LA0LE_1RC1LE_1RD1LF_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2054_05 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RC_0LD0LE_0RA1LF_1LE1RB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0LC_0RD0RE_0LA1RF_1RE1LB_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2054_06 : ~halts (TM_from_str "1RB1RG_1RC1LB_1RD0RD_1LE0LD_1RF1LD_1RA0RF_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2054_07 : ~halts (TM_from_str "1RB1RG_1RC1LG_1RD1RC_1LE0RC_1RA0LF_0LE1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RG_1LD1LC_1RE0LC_1LA0RF_0RE1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2054_08 : ~halts (TM_from_str "1RB1RG_1RC1RF_0LD0RF_0LD1LE_---0LA_1LA1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_0RD0LF_0RD1RE_---0RA_1RA1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D [0] [0] [1] [0] 5000%N. Qed.
