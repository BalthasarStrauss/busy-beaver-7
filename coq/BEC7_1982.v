(* BEC7_1982.v — 13 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1982) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1982_00 : ~halts (TM_from_str "1RB1RG_0RC1RF_1RD0RA_1LE1RC_1LB0LE_---0LG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LF_1LD0LA_1RE1LC_1RB0RE_---0RG_1LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=111 *)
Lemma bec7_1982_01 : ~halts (TM_from_str "1RB1RG_1LC0LD_---1LA_1RF1LE_0LD0LB_1RD0RF_0RA1RG") c0.
Proof. solve_becpos7_vm 1000%N 0%nat B D (@nil Sym) (@nil Sym) [1;0;1] [1;1;1] [0;1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1982_02 : ~halts (TM_from_str "1RB1RG_1LC0LD_0LC1LA_0RF1RE_1RD---_1LC1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RD_0RC1RA_0LF1LE_1LD---_1RC1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1982_03 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RA0LD_0RE0RD_1LF1RD_0LB---_0RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RF_1LA0RD_0LE0LD_1RF1LD_0RB---_0LG1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B C [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1982_04 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC1LB_0RB1LF_0RA---_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC1RB_0LB1RF_0LA---_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1982_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_0LC1LB_0RF---_1RF1RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0RD_0RC1RB_0LF---_1LF1LG_1LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1982_06 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RD1RC_1LE0RC_0LE0LF_1RA1RD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0LD1LC_1RE0LC_0RE0RF_1LA1LD_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1982_07 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_0RE1RB_1RD0RF_1RA---_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_0LE1LB_1LD0LF_1LA---_1RA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1982_08 : ~halts (TM_from_str "1RB1RG_1LC1RC_0RE1RD_---1RE_1LF1RE_0LF1LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LC_0LE1LD_---1LE_1RF1LE_0RF1RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1982_09 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0LC_1LE1RF_1LC1RE_0RC0RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_0LD0RC_1RE1LF_1RC1LE_0LC0LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1982_10 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0LG_1LE0RC_1RA0LF_0LE1LD_0RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1LD0RG_1RE0LC_1LA0RF_0RE1RD_0LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1982_11 : ~halts (TM_from_str "1RB1RG_1RC0RB_0LD1LA_0LE1LC_0LF1LD_1RA---_1RB1LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1982_12 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD---_1RG1LE_1LF0LE_1RA0LD_0RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD---_1LG1RE_1RF0RE_1LA0RD_0LF0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
