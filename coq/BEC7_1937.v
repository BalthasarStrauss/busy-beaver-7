(* BEC7_1937.v — 14 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1937) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1937_00 : ~halts (TM_from_str "1RB1RG_0LB1RC_0RD---_1LE1RF_0LE1LA_0RE1RD_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1LC_0LD---_1RE1LF_0RE1RA_0LE1LD_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=10 *)
Lemma bec7_1937_01 : ~halts (TM_from_str "1RB1RG_0LC---_0RE1LD_0LC0LD_1LF0RE_0RG1RE_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0LE1RD_0RC0RD_1RF0LE_0LG1LE_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1937_02 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RC0RD_1LE0LE_0LF---_1LC1LB_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LA_1LC0LD_1RE0RE_0RF---_1RC1RB_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A F C [0] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1937_03 : ~halts (TM_from_str "1RB1RG_0RC0RG_0RD---_1LE1RB_1LF1RE_0RD0LF_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LG_0LD---_1RE1LB_1RF1LE_0LD0RF_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=0001 *)
Lemma bec7_1937_04 : ~halts (TM_from_str "1RB1RG_0RC1LG_1LD0RB_0LE---_1LF1LE_1RC0LC_1RA0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat C B B (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1937_05 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LA1RC_1RE1RG_0RF---_0LF0LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LD_1RA1LC_1LE1LG_0LF---_0RF0RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1937_06 : ~halts (TM_from_str "1RB1RG_1LC---_1RD0LC_0RE1RD_1LF1RA_1LC0RC_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1LD0RC_0LE1LD_1RF1LA_1RC0LC_1RD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1937_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC1RF_1LB0RD_1RE0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC1LF_1RB0LD_1LE0LA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1937_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_0LC0LF_1RF---_0RA1LB_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE0RD_0RC0RF_1LF---_0LA1RB_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D F [1] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1937_09 : ~halts (TM_from_str "1RB1RG_1LC0RE_---1LD_1RB0LD_0RA1RF_1RA0LA_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_---1RD_1LB0RD_0LA1LF_1LA0RA_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1937_10 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RD0LC_0LB1RE_1RF0LF_1LF0RB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0LD0RC_0RB1LE_1LF0RF_1RF0LB_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1937_11 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RD0LC_0LE1RF_1LC0RB_1RG---_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0LD0RC_0RE1LF_1RC0LB_1LG---_1RE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1937_12 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LC_1RE1LC_---0RA_1RB0RA_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD0RC_1LE1RC_---0LA_1LB0LA_0LE0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1937_13 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD1RB_0LE1LA_1RG1LF_1LE0LF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD1LB_0RE1RA_1LG1RF_1RE0RF_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.
