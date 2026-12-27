(* BEC7_682.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 682) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_682_00 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RC_0LE1RG_0LA1LE_0LB1LB_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_682_01 : ~halts (TM_from_str "1RB0LF_1RC1LD_1RD---_1RE0RA_1LA0RG_0LA1LE_1RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_1LD---_1LE0LA_1RA0LG_0RA1RE_1LE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_682_02 : ~halts (TM_from_str "1RB0LG_0LC---_1LB0LD_1LE0RD_0LF1LE_1RG1LA_1RD0RC") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_682_03 : ~halts (TM_from_str "1RB0LG_0LC0RB_1RD1LC_0LE0RD_0RC1LF_0LA1RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_682_04 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RA0LD_1LE1LG_0RB---_0RB1LB_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_682_05 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RE1RD_1LC1LD_---0LF_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_682_06 : ~halts (TM_from_str "1RB0LG_0LC1LD_1LD0RC_0LE1LD_1RF1LF_1RC1LA_---0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_682_07 : ~halts (TM_from_str "1RB0LG_0LC1LG_---1LD_0LE0RD_1RF1LA_1RD1LF_1LF0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_682_08 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RD1LC_0LE0RD_0RC1LF_1RE0LA_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_682_09 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD1RF_1LE0RA_1RB0LE_---1RG_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD1LF_1RE0LA_1LB0RE_---1LG_1RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_682_10 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD0RG_1LE0RD_0LE1LF_1RB0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LF_0LD0LG_1RE0LD_0RE1RF_1LB0LA_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_682_11 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RE0LD_0LC1LB_0RB1RF_1RA0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_1LE0RD_0RC1RB_0LB1LF_1LA0LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_682_12 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE1LA_0RB1LA_0LF---_1RB0LD_1LA0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_682_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF1LD_0RB1LB_0RC1RA_---0LE_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_682_14 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LG1LD_1LE1LB_1RB---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_682_15 : ~halts (TM_from_str "1RB0LG_1LC1LD_1RD1LB_1LC1RE_---0RF_0RE1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_682_16 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RA0RD_1LF1RE_1RD---_1LG0LF_1RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_0LA0LD_1RF1LE_1LD---_1RG0RF_1LC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_682_17 : ~halts (TM_from_str "1RB0LG_1LC1RE_---1LD_1LA1LC_1RF0RE_0LG1LB_0LA0RF") c0.
Proof. solve_bec7_vm 1000%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_682_18 : ~halts (TM_from_str "1RB0LG_1LC1RE_---1LD_1LA1LC_1RF0RF_0LG0RE_0LA0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat D E F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=001 *)
Lemma bec7_682_19 : ~halts (TM_from_str "1RB0LG_1LC1RG_1LD0LC_0LE0RF_1RF---_0RG0LB_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LG_1RD0RC_0RE0LF_1LF---_0LG0RB_1LA0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat G C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_682_20 : ~halts (TM_from_str "1RB0LG_1RC---_0LD0RC_0RB1LE_1LG1LF_0LA0LB_0LA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_682_21 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RA_0RE1RB_1LF0RE_0LF0LA_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1LD0LA_0LE1LB_1RF0LE_0RF0RA_1LE1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_682_22 : ~halts (TM_from_str "1RB0LG_1RC0LE_1LD0RF_1LA1LD_1LB1LE_0RC1RB_---1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_682_23 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF0RD_1LA0LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_682_24 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1LE0LF_1RA1LE_1LD1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
