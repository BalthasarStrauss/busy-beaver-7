(* BEC7_1513.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1513) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1513_00 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RB_0RF0LE_1LD0LD_1RG1RA_0RG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LB_0LF0RE_1RD0RD_1LG1LA_0LG1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1513_01 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RC_1LA1LE_1LG1LC_1RC1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1513_02 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0LG_0LB1LE_0LA0RF_0RC0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1513_03 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_0LE0LF_1LA1LD_0LG0RB_0RC1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1513_04 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_0LE0RC_1LG1LF_0LG0RE_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1513_05 : ~halts (TM_from_str "1RB---_1RC1LD_1RD0RG_1LE0RC_0LA0LF_0LE0LB_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1LD0LG_1RE0LC_0RA0RF_0RE0RB_0RA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F B [1] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1513_06 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RC_0LD0LE_1RA1RF_1LD0RG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LE_1RD0LC_0RD0RE_1LA1LF_1RD0LG_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1513_07 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RE_1RG1LC_1LE0LF_0LC0RA_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat C G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1513_08 : ~halts (TM_from_str "1RB0LA_0LC0RE_0RF1LD_1RB0LG_1RF---_1RG0RC_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_0LF1RD_1LB0RG_1LF---_1LG0LC_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1513_09 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LG1LD_1LA1RG_1RG1RF_0RD---_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1RG1RD_1RA1LG_1LG1LF_0LD---_1LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1513_10 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RD1LC_---1RE_0RF0RB_1RG1LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1LD1RC_---1LE_0LF0LB_1LG1RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1513_11 : ~halts (TM_from_str "1RB0LA_0RC0LA_1LD0RE_0LD1LB_1LF---_1RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RA_1RD0LE_0RD1RB_1RF---_1LG0LF_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1513_12 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1LE_1LB1RE_0RF0RG_---1RC_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1RE_1RB1LE_0LF0LG_---1LC_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1513_13 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0LE_1LF0RD_0RG1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0RE_1RF0LD_0LG1LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1513_14 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0LE_1RF0RD_0RF0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0RE_1LF0LD_0LF0LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1513_15 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RF_0RE0RA_---1LF_1LA1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LF_0LE0LA_---1RF_1RA1LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1513_16 : ~halts (TM_from_str "1RB0LA_1LB1LC_0RD0LF_1RE1RD_1LF0RG_---1LA_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB1RC_0LD0RF_1LE1LD_1RF0LG_---1RA_0LB1RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1513_17 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1LF0RC_1RG1RF_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1RF0LC_1LG1LF_1RC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1513_18 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_1RG1RE_1LF0RC_1RB1RF_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_1LG1LE_1RF0LC_1LB1LF_1RB0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1513_19 : ~halts (TM_from_str "1RB0LA_1RC0RE_0RD0RC_0LE0RB_0LF---_1RB1LG_0LA1LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1513_20 : ~halts (TM_from_str "1RB0LB_0RC---_1RD1RE_0LE0RD_0LA1LF_1LG1LG_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1513_21 : ~halts (TM_from_str "1RB0LC_0RC0RE_1RD1LC_1LA0RD_0RF0RE_1LF1RG_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1513_22 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD0LC_1RE1LC_1RF0RE_0LB1RE_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1513_23 : ~halts (TM_from_str "1RB0LC_1LA0LF_1RD1LB_1RE1LD_0LC0RE_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1513_24 : ~halts (TM_from_str "1RB0LC_1LA1RB_0LD1LC_1RE1LF_0RB0RE_1RG---_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
