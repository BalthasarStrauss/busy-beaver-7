(* BEC7_1252.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1252) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1252_00 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0LG_0LE0LD_1RF0RB_1RE0RA_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1RD0RG_0RE0RD_1LF0LB_1LE0LA_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_1252_01 : ~halts (TM_from_str "1RB0RC_1RC1LF_0RD0LD_1LE0RA_1LB---_1LG1RD_0LB0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [0;0;1] [1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1252_02 : ~halts (TM_from_str "1RB0RC_1RC1RB_1LD0RB_1RF0LE_0LD1LE_1RA0RG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LB_1RD0LB_1LF0RE_0RD1RE_1LA0LG_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1252_03 : ~halts (TM_from_str "1RB0RD_0LC0RB_1RA1LC_1LE1LG_1LF---_1LA0LD_1LF0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1252_04 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0RB_0LE0LF_1LG0LF_1LF1RA_0LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C D [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1252_05 : ~halts (TM_from_str "1RB0RD_0RC0RD_1LA1RC_1LE1RD_0LF0LE_---1LG_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LD_1RA1LC_1RE1LD_0RF0RE_---1RG_1LG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1252_06 : ~halts (TM_from_str "1RB0RD_0RC0RG_1LD1RF_1LE0RE_1RB0LE_1RA0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LG_1RD1LF_1RE0LE_1LB0RE_1LA0RC_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=4 qL=- d1=0110 *)
Lemma bec7_1252_07 : ~halts (TM_from_str "1RB0RD_0RC1RF_1LD1RE_0LE0LD_0RA0LC_0RG1LC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LF_1RD1LE_0RE0RD_0LA0RC_0LG1RC_1RE---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 4%nat B E (@nil Sym) (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1252_08 : ~halts (TM_from_str "1RB0RD_0RC1RF_1RD1RG_1LE1RD_1LA0LE_0RC---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LF_1LD1LG_1RE1LD_1RA0RE_0LC---_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1252_09 : ~halts (TM_from_str "1RB0RD_1LC1RA_1RA1LB_0LE0RA_1LE0LF_1LB0LG_---1RD") c0.
Proof. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1252_10 : ~halts (TM_from_str "1RB0RD_1LC1RA_1RD0LC_0LE0RF_1LA1LB_1RB1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_1LD0RC_0RE0LF_1RA1RB_1LB1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1252_11 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_0LE---_1LF1LG_1LA0LG_1RB0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1252_12 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LD0RC_0RB1LE_0LF0RD_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1252_13 : ~halts (TM_from_str "1RB0RD_1RC1LG_0RD---_1RE1RD_1LF0RE_0LF0LG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RG_0LD---_1LE1LD_1RF0LE_0RF0RG_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1252_14 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD---_0RE1RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LF_1RD---_0LE1LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1252_15 : ~halts (TM_from_str "1RB0RE_0LC1LB_0LD1RD_1LE---_0RA1RF_1RA0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1252_16 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1RF_1LE1LB_1RB0LE_---1RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1LF_1RE1RB_1LB0RE_---1LG_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1252_17 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1RF_1LE1RA_1RB0LE_---1RG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1LF_1RE1LA_1LB0RE_---1LG_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1252_18 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA1RC_0LC0RG_1LF1RE_0LA0LF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA1LC_0RC0LG_1RF1LE_0RA0RF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1252_19 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD1RC_0RB0LD_0RF0RG_0LA1RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD1LC_0LB0RD_0LF0LG_0RA1LA_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1252_20 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1LB_1LF1RG_1RG---_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1RB_1RF1LG_1LG---_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1252_21 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RE1RG_1RB0RF_1RD---_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LE1LG_1LB0LF_1LD---_1RA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1252_22 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD0LD_0RE0LC_1RA1RF_0RA---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD0RD_0LE0RC_1LA1LF_0LA---_1LB1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1252_23 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RG_1LA1RD_1LF1RE_0LA0LF_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD0LG_1RA1LD_1RF1LE_0RA0RF_0LD1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1252_24 : ~halts (TM_from_str "1RB0RE_1RC0LD_0RD0RG_1LA1RD_1LF1RE_0LA0LF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RD_0LD0LG_1RA1LD_1RF1LE_0RA0RF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
