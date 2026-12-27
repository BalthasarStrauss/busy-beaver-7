(* BEC7_166.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 166) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_166_00 : ~halts (TM_from_str "1RB---_1LC0RB_0LE1LD_1LA1LF_1LE1LF_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_166_01 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_1LF0RE_0RD1RE_0LC1LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_166_02 : ~halts (TM_from_str "1RB---_1LC1LB_1RE0LD_1LB1LE_0LB1RF_0LA0RG_1RG0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_166_03 : ~halts (TM_from_str "1RB---_1LC1LG_1LD0LB_1RE1LD_1RF0RE_0LG0RE_0LC0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_166_04 : ~halts (TM_from_str "1RB---_1LC1RA_0RE1LD_1RE1RF_1RB1RC_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LE1RD_1LE1LF_1LB1LC_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_166_05 : ~halts (TM_from_str "1RB---_1LC1RA_1RG0RD_1LE1RD_0LF0LE_0RB0LC_1RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1LG0LD_1RE1LD_0RF0RE_0LB0RC_1LF0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_166_06 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0RB_0RF1RG_1LD1RF_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE0LB_0LF1LG_1RD1LF_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_166_07 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_1RD1RF_1LD0RG_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_1LD1LF_1RD0LG_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_166_08 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_0RF0LD_1RB0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_0LF0RD_1LB0LG_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_166_09 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0LD_0RF0RC_1RG0LG_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0RD_0LF0LC_1LG0RG_1LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_166_10 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_0RE1RF_1RD1RA_1LG0RF_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RC_0LE1LF_1LD1LA_1RG0LF_0RG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_166_11 : ~halts (TM_from_str "1RB---_1LC1RG_1RD1RC_1LE0RC_1RB0LF_0LE1LD_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1LD1LC_1RE0LC_1LB0RF_0RE1RD_1LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_166_12 : ~halts (TM_from_str "1RB---_1RC---_1LD0LE_0LG1LC_1RF1LE_0RC0RF_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_166_13 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LF_0LA1LE_0LG1LB_1RB1LF_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_166_14 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB0LE_1RG0LF_1LA0LG_1LF1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_166_15 : ~halts (TM_from_str "1RB---_1RC1LD_0LD1LE_1LB0LC_0LB1RF_0RG0RF_0LA0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_166_16 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0LA_0LE0RC_1LE1LF_0RG0LG_0LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_166_17 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0RG_1LE0RC_1LF0LB_0LA0LE_0LB1LB") c0.
Proof. solve_bec7_vm 1000%N 2%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_166_18 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LD_0LE1RD_1LF1LC_1RG1LE_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_166_19 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1RF0LE_0LD1LC_1RC1RG_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1LF0RE_0RD1RC_1LC1LG_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_166_20 : ~halts (TM_from_str "1RB0LA_0LC0RD_0RE1LA_1RE---_1RF0RC_1RG0RD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_0LE1RA_1LE---_1LF0LC_1LG0LD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_166_21 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RD1LC_0RE0RB_1LA---_1RG1LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1LD1RC_0LE0LB_1RA---_1LG1RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_166_22 : ~halts (TM_from_str "1RB0LA_0LC1RD_0LG1LD_0LE0RG_1LF---_1LA0LG_0RD0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_166_23 : ~halts (TM_from_str "1RB0LA_0RC---_1LD0LC_1RE1LC_0RF0RE_1LG1RA_0LG1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_166_24 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RD_1LA1RE_1RB0RF_1RA0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LD_1RA1LE_1LB0LF_1LA0LA_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.
