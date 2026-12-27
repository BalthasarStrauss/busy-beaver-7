(* BEC7_920.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 920) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_920_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_1LE0RC_0LF1RB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_920_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LG_1LE1RE_1LF0LC_1RA0LD_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_920_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_0LF1LE_0LD1RA_1RB1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_920_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_1LE0RC_0LF0RE_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_920_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RD_0LB1LE_0LF1RB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_920_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RA_0LE0LE_1LF0LG_1RA1LD_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_920_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD1RB_0LE0LC_1LF0LD_1LG1LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_920_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LE0LD_1RF0LF_0LG1RD_1RA---") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_920_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LA1LE_0LC0RD_0LG0RA_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_920_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF1LE_0LG1LB_1LF0LA_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_920_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF1LE_0RC1RA_1LF0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_920_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF1RE_1LB1LE_1LF0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_920_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RG_1LF1LE_0LC0LC_1LA---_0LE1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_920_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_---0LE_1RB1LF_0RC0LG_0LF0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_920_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_1LA1LE_0LF0RD_1LD0LG_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_920_15 : ~halts (TM_from_str "1RB1LA_1RC0RF_0RD1RC_1LE1RD_0LA0LE_0RG1RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_0LD1LC_1RE1LD_0RA0RE_0LG1LC_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_920_16 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD---_1LE0RD_0LE0LA_1RD1RG_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD---_1RE0LD_0RE0RA_1LD1LG_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_920_17 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0LF_1LA0RE_0RD0LA_1LC1LG_---1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_920_18 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0RG_0RE1RG_1LF0RE_0LF1LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1LD0LG_0LE1LG_1RF0LE_0RF1RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_920_19 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD1RC_1LE0RC_1RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0LD1LC_1RE0LC_1LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_920_20 : ~halts (TM_from_str "1RB1LB_1RC0LB_0RD0RF_1LE1RC_0LA---_1RG0RF_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_0LD0LF_1RE1LC_0RA---_1LG0LF_1LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_920_21 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RG1RE_1RF0LF_1RC1RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LG1LE_1LF0RF_1LC1LF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_920_22 : ~halts (TM_from_str "1RB1LC_0LA---_1LD1LE_1RE0LG_1LA0RF_0RE1RD_1LD1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_920_23 : ~halts (TM_from_str "1RB1LC_0LA---_1RD1RE_1LA0RC_0RF0LC_1LG0RE_0LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LD1LE_1RA0LC_0LF0RC_1RG0LE_0RG1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_920_24 : ~halts (TM_from_str "1RB1LC_0LA0RG_1LD1LE_1RC---_0LF0LE_1RG1LE_0RB0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.
