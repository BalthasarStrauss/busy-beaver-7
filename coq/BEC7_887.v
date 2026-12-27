(* BEC7_887.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 887) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_887_00 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RE_1LA0RA_---0LB_1RG1RB_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LE_1RA0LA_---0RB_1LG1LB_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_887_01 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_---1RF_0LB0RD_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_---1LF_0RB0LD_1LB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_887_02 : ~halts (TM_from_str "1RB0LA_1LC---_1LE0LD_1LC0LB_1RF1LE_1RG0RF_0LA0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_887_03 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1LF0RC_1RB1RF_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1RF0LC_1LB1LF_1LE0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_887_04 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RE0LD_0LC1RC_1RF0RG_0RG---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_0LE0RD_0RC1LC_1LF0LG_0LG---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_887_05 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LF0RD_---1LE_1LA1RE_1RE1RG_0RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_1RF0LD_---1RE_1RA1LE_1LE1LG_0LC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_887_06 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE1LA_---0RC_1RF0RE_1RG1RE_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE1RA_---0LC_1LF0LE_1LG1LE_0RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_887_07 : ~halts (TM_from_str "1RB0LB_0LC1LB_1LD1RC_1LE1LA_1LF---_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_887_08 : ~halts (TM_from_str "1RB0LB_1LA0RC_1RC0RD_0RE1RG_1LF0RE_0LF1LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0LC_1LC0LD_0LE1LG_1RF0LE_0RF1RA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_887_09 : ~halts (TM_from_str "1RB0LB_1LC0LA_1RF0LD_1LE---_1LB1RG_0RG0RF_1RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RA_1LF0RD_1RE---_1RB1LG_0LG0LF_1LE0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_887_10 : ~halts (TM_from_str "1RB0LB_1LC1LG_1LD0LB_1RE1LD_0LF0RE_0RD0LA_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_887_11 : ~halts (TM_from_str "1RB0LB_1RC0RA_0RD---_1RE0RE_1LF1RD_1LG0LF_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LA_0LD---_1LE0LE_1RF1LD_1RG0RF_0RB1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_887_12 : ~halts (TM_from_str "1RB0LB_1RC0RE_1RD0RG_1LB1RC_1LF1RE_0LA0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LE_1LD0LG_1RB1LC_1RF1LE_0RA0RF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_887_13 : ~halts (TM_from_str "1RB0LB_1RC0RF_1RD0RA_1LE1RD_1LB0LE_0RG0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LF_1LD0LA_1RE1LD_1RB0RE_0LG0RC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_887_14 : ~halts (TM_from_str "1RB0LB_1RC1LA_1RD---_1LB0RE_0RF1RF_1LG1RF_1RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RA_1LD---_1RB0LE_0LF1LF_1RG1LF_1LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_887_15 : ~halts (TM_from_str "1RB0LC_0LC0LB_0RE1RD_1LB1RD_1RC0RF_1RG---_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RB_0LE1LD_1RB1LD_1LC0LF_1LG---_1RA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_887_16 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LB0LD_1LA1LD_1RF0RE_1RG---_0LC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_887_17 : ~halts (TM_from_str "1RB0LC_0RC0RB_0LD1LG_1LE1LB_0LA1LF_1LC---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_887_18 : ~halts (TM_from_str "1RB0LC_0RC0RB_0LD1LG_1LE1LG_0LA0LF_1LE---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_887_19 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LD1RF_1LE0LF_1RB0LE_0RG1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LD_1RD1LF_1RE0RF_1LB0RE_0LG1LA_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_887_20 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LC_1LD0LE_1RF1LE_0RG0RF_1LB0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_887_21 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LG_0RE1RA_1RF0RD_1LC---_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_887_22 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD1LC_0RB0LG_1RF0LE_0RF1RA_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_887_23 : ~halts (TM_from_str "1RB0LC_1LA1LF_0RD0RC_1LE1RC_0LB---_0LE1RG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_887_24 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RE0LD_0LC0LG_0RB1RF_1RB1RC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LE0RD_0RC0RG_0LB1LF_1LB1LC_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.
