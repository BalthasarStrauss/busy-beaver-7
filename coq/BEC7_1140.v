(* BEC7_1140.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1140) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1140_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LE_1RA1LE_0LC0RF_1RB1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1140_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_1RE1LD_1LG1LF_1LE0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1140_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF0LE_0RF1RE_1LF0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1140_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RG_1LA1LE_0LF1RB_1LC0LF_---1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1140_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RG_1RA1LE_0LC0LF_0RE1LF_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1140_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LF_---1RE_1LG0LC_0LG0RA_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1140_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_1LA1LE_0LF0LC_1LG0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1140_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_1LA1LE_0LG1LF_0RG---_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1140_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_1LG1LE_0LF0LF_1LD0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1140_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RF_1LG1LE_0LD1RC_---0LA_0RF1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1140_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RF_1RA1LE_0LG0RC_---0LB_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1140_11 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0RD_1RE1RD_1LF---_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1LD0LD_1LE1LD_1RF---_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1140_12 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0RF_1LE0RD_0LE0LA_1RD1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1LD0LF_1RE0LD_0RE0RA_1LD1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1140_13 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LB---_1LE0RE_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0RB---_1RE0LE_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1140_14 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0RG_1LE1RD_0LA0LE_---0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_0LD0LG_1RE1LD_0RA0RE_---0LC_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1140_15 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD1RC_1LE0RD_0LE0LF_1RB1LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_1LD1LC_1RE0LD_0RE0RF_1LB1RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1140_16 : ~halts (TM_from_str "1RB1LB_0LC1LF_1RD1LC_0RD1RE_1LA1LG_1LB---_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1140_17 : ~halts (TM_from_str "1RB1LB_0RC1LD_1LD0LE_0LC1LF_1LA---_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1140_18 : ~halts (TM_from_str "1RB1LB_1LC0RD_1RE1LA_0RB1RE_1RB0LF_1LE1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=0 d1=1 *)
Lemma bec7_1140_19 : ~halts (TM_from_str "1RB1LB_1LC1RF_1LD1LB_0RD0LE_1LA---_0RB1LG_1RD0LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1140_20 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD0RC_1LE0RA_0LA1LE_0LB1LG_0LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1140_21 : ~halts (TM_from_str "1RB1LB_1RC1LB_1RD0RD_1RE1RD_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RB_1LD0LD_1LE1LD_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1140_22 : ~halts (TM_from_str "1RB1LB_1RC1LG_0RD0RC_1LD0LE_1RF1LE_0LA0RD_1LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1140_23 : ~halts (TM_from_str "1RB1LC_0LC1LE_0LA1RD_1LB---_1RF1LE_0RG0RF_0LD0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1140_24 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RE_0LC---_1RB0LG_0LE0RF_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
