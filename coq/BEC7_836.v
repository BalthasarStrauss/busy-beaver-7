(* BEC7_836.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 836) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_836_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD1RC_1LE0LF_0LB1LE_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_836_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD1RC_1LE0LF_1RD1LE_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_836_02 : ~halts (TM_from_str "1RB1LA_0RC0RC_1RD0RE_1LE0RE_1LG0LF_1LD0RA_1RF---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat D C (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [1;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_836_03 : ~halts (TM_from_str "1RB1LA_0RC0RE_0RD0LD_1LA---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_0LD0RD_1RA---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_836_04 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD1LC_0LB0RD_0RA0LF_1LC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_836_05 : ~halts (TM_from_str "1RB1LA_0RC1RD_0LC1LA_1RE0RG_0RF---_1LC0RF_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LD_0RC1RA_1LE0LG_0LF---_1RC0LF_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_836_06 : ~halts (TM_from_str "1RB1LA_1LC0RB_0LC0RD_1RE0LE_1LF0RA_1RC1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LB_0RC0LD_1LE0RE_1RF0LA_1LC1RG_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_836_07 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RE1LD_1LA---_1LF0RE_0LG0LC_0LC1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_836_08 : ~halts (TM_from_str "1RB1LA_1LC0RD_0RD1LB_---0RE_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_0LD1RB_---0LE_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_836_09 : ~halts (TM_from_str "1RB1LA_1LC1LE_0LA1LD_1RB0LG_1RF0LE_0RF0RB_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_836_10 : ~halts (TM_from_str "1RB1LA_1LC1LE_1LF1LD_0RD0RB_1RD0LE_1LG0LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_836_11 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE0LG_0RE0RB_1RE0LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat F E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_836_12 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_1LE0LF_1LA---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_836_13 : ~halts (TM_from_str "1RB1LA_1LC1LG_0LA1LD_1LE---_0RF1RG_0RF0RB_1RF0LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_836_14 : ~halts (TM_from_str "1RB1LA_1RC0LC_1RD1RF_1LE0RD_0LE0LA_1RG1RC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RC_1LD1LF_1RE0LD_0RE0RA_1LG1LC_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_836_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF0RE_0LA1RE_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_836_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LB_0LE1LD_1RA0LF_---1LG_1LE0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_836_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_0LE1LD_1LF0LE_1LG0RD_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_836_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_0LE1LD_1LF0LG_1RA0RD_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_836_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_0RF1LF_0LG---_1RB1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_836_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0RE1LC_0LF---_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_836_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1RC1LE_0LF1RA_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_836_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_0LG1LE_0LF1RA_0RC---_1RB1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_836_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LC_0LE1LA_1LF---_1RA0LG_0LC0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_836_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD1RE_1LB0LA_1LF---_1RD0LG_1LB1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
