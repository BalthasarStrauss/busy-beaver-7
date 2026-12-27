(* BEC7_950.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 950) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_950_00 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_1RG1RA_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_950_01 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB1LF_1RA1LE_0RG---_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_950_02 : ~halts (TM_from_str "1RB0RA_1LC0LF_---0LD_1LE0LC_1LF1LG_1RA1RF_0RG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RF_---0RD_1RE0RC_1RF1RG_1LA1LF_0LG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_950_03 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LG1LD_1RE---_0RG1LF_0LB0RE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_950_04 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LF1LD_0LE---_0RB1LE_1RA1LF_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_950_05 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE1LD_1RC0LB_1LF---_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_950_06 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE0RB_0RB1LE_1RC---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_950_07 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE1LD_0LB---_0RF1LF_1RA1LF_0LB0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_950_08 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE1LD_1LC0LB_0RE0LF_1RA1LF_---0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_950_09 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC0RA_1LB1RF_1RG0LE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC0LA_1RB1LF_1LG0RE_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_950_10 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC1LG_1LF1RE_1LB1RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC1RG_1RF1LE_1RB1LA_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_950_11 : ~halts (TM_from_str "1RB0RA_1LC0RC_0LF0LD_1LE0LG_0LB---_1RA1LG_1LF0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_950_12 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RF1LD_1RC0LE_1LB0LE_1RA1LF_---1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_950_13 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF1LD_0LE0LE_1LC0LE_1RA1LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_950_14 : ~halts (TM_from_str "1RB0RA_1LC1RB_0LF0LD_0RE1LD_1LB0LF_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_950_15 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LA0LD_1LB0LD_1RB0RF_0LC0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LE_1RA0RD_1RB0RD_1LB0LF_0RC0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_950_16 : ~halts (TM_from_str "1RB0RA_1RC---_1LD0RA_1RA1RE_1LC0LF_0LE0LG_1LE1RG") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E A (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_950_17 : ~halts (TM_from_str "1RB0RA_1RC1LD_0LD1LE_1LB0LC_0LF1RA_0LG1RG_0RB---") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_950_18 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD0LG_1RF0LE_---1LC_0RA0LC_1LB1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_950_19 : ~halts (TM_from_str "1RB0RA_1RC1RF_1RD1RG_1LE1LD_1LF0LE_1RA1LE_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_950_20 : ~halts (TM_from_str "1RB0RB_0LC0RA_0LD0RB_1RE0LA_1LF1RA_---1LG_1LD1LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_950_21 : ~halts (TM_from_str "1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1LG1RA_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_950_22 : ~halts (TM_from_str "1RB0RB_0LC1LB_1RD0LB_1RE0RE_1RF0RD_1LF0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_950_23 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RF0RD_1LE1RD_0LC0LE_1RA1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_1LF0LD_1RE1LD_0RC0RE_1LA1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=10 *)
Lemma bec7_950_24 : ~halts (TM_from_str "1RB0RC_0LA---_0LD1RD_0RE1LG_1RF0RA_1RC1RE_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0RD1LD_0LE1RG_1LF0LA_1LC1LE_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F G G [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.
