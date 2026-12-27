(* BEC7_995.v — 12 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 995) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_995_00 : ~halts (TM_from_str "1RB1RF_1RC1RE_0RD0RE_1LA---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LE_0LD0LE_1RA---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_995_01 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD1RC_1LE0LD_0RA0RG_0RA0RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LE_1RD1LC_1RE0RD_0LA0LG_0LA0LF_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_995_02 : ~halts (TM_from_str "1RB1RF_1RC1RE_1RD0RE_1RE---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LE_1LD0LE_1LE---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_995_03 : ~halts (TM_from_str "1RB1RG_0LC---_0RD1RC_1LE1RA_1LF0RF_1RC0LF_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0LD1LC_1RE1LA_1RF0LF_1LC0RF_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_995_04 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RC_0RE0LD_1LC1RF_0LD0RG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LC_0LE0RD_1RC1LF_0RD0LG_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_995_05 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LC0LD_1LE1LF_1RB1LD_---0RA_0LC0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_995_06 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_1LE1RB_0RF0LE_0LB1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD0LA_1RE1LB_0LF0RE_0RB1LB_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_995_07 : ~halts (TM_from_str "1RB1RG_0RC1RE_0LD0RB_0LD1LA_0RF---_0LA1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_0RD0LB_0RD1RA_0LF---_0RA1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_995_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC1LE_1LB0RF_---1RA_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC1RE_1RB0LF_---1LA_0LC1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_995_09 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC1RF_1LB0RD_1RE---_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC1LF_1RB0LD_1LE---_1RA0RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_995_10 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD0LD_1RE0LC_1RB0RF_0RA0RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD0RD_1LE0RC_1LB0LF_0LA0LB_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_995_11 : ~halts (TM_from_str "1RB1RG_1RC0RG_0LD0LF_1LF1RE_1RD---_0RG0LC_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LG_0RD0RF_1RF1LE_1LD---_0LG0RC_0LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C F [1] [0] [0;1] [1;1] 5000%N. Qed.
