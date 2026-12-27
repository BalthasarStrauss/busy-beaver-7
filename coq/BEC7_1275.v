(* BEC7_1275.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1275) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=10 *)
Lemma bec7_1275_00 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RD_0LA0RC_1RG0LF_0RD0LE_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1LD0LD_0RA0LC_1LG0RF_0LD0RE_0LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C E E [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1275_01 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LA_1LE---_0RF1LC_1LA0LG_1LF0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1275_02 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LC_1RA0LE_1LF0RE_0LA0LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1275_03 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RG1LD_1LE---_1RA0LC_0LE1LF_0LD0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1275_04 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LE1LA_0RB1RE_1RB0LG_0LD---_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1275_05 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD1LC_1RE0RD_0LF1LG_0LA1LE_---0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1275_06 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_---1RF_0RB0RG_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_---1LF_0LB0LG_1RB1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1275_07 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_0LC1RF_1RG0RB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_0RC1LF_1LG0LB_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1275_08 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RC_0LE0RE_0LA1RB_0LG1LF_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1275_09 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD1RB_1RE0LG_1LF---_1LA0LF_0LG0LB") c0.
Proof. solve_bec7_vm 1000%N 3%nat F B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1275_10 : ~halts (TM_from_str "1RB1LF_1RC1LB_0LD0RC_1RB1RE_1LA0LE_---0RG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1275_11 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD1LG_0RE---_1LA0RD_0LF0LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LE_0LD1RG_0LE---_1RA0LD_0RF0RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1275_12 : ~halts (TM_from_str "1RB1LG_0LB0RC_0RD---_1LE1RC_1LF0LE_0RF1RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB0LC_0LD---_1RE1LC_1RF0RE_0LF1LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1275_13 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RA1LD_0LE0RC_1LF1RG_0RD---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1275_14 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LA1LD_1LE---_0LB0LG_1RB0RB_1LA0LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1275_15 : ~halts (TM_from_str "1RB1LG_0LC1RF_---0LD_1LE1LD_1RB0LA_1LE0RF_1RD0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1275_16 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD0RB_0LE0LF_---0LF_1LF1RA_0LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1275_17 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LD0RB_0RE1LC_---0RF_1LF0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1275_18 : ~halts (TM_from_str "1RB1LG_0RC1RE_0RD---_1LE0RD_0LE1RF_1LA0RB_1RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LE_0LD---_1RE0LD_0RE1LF_1RA0LB_1LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1275_19 : ~halts (TM_from_str "1RB1LG_1LC0LA_1LD1LC_1RE0LC_0LB0RF_0RE1RD_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=1 *)
Lemma bec7_1275_20 : ~halts (TM_from_str "1RB1LG_1LC0LD_1LE1LD_0LB0RF_0LF---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1275_21 : ~halts (TM_from_str "1RB1LG_1LC0LG_0RA1RD_1LE1RD_1LF0LE_1RA1RC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RG_0LA1LD_1RE1LD_1RF0RE_1LA1LC_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1275_22 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RD1LC_1RE0RD_0LB1RE_0LG1RC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1275_23 : ~halts (TM_from_str "1RB1LG_1RC---_1RD1LA_1RE0LE_1LF0RE_0LC1LF_1LF0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat F E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1275_24 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RC_---1LE_0LG1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
