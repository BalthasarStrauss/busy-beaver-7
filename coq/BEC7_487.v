(* BEC7_487.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 487) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_487_00 : ~halts (TM_from_str "1RB0LF_0LB1LC_1LD1LA_0RE1RF_1LB0RD_1RG1RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB1RC_1RD1RA_0LE1LF_1RB0LD_1LG1LE_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_487_01 : ~halts (TM_from_str "1RB0LF_0LC0LF_0LD1RC_0LE1LB_0RF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_487_02 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0RE_1LE0RE_1RC0LA_0LA1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0LE_1RE0LE_1LC0RA_0RA1RG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_487_03 : ~halts (TM_from_str "1RB0LF_0RC0RE_1RD1LC_0LE0RD_1RC1LA_1RC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_487_04 : ~halts (TM_from_str "1RB0LF_0RC1RC_1RD1LC_0LE0RD_1RC1LA_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_487_05 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RE_0RE0RD_1RC0RG_0LA1RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LE_0LE0LD_1LC0LG_0RA1LC_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_487_06 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD0RC_0LD1RE_0LF0RA_1RC1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD0LC_0RD1LE_0RF0LA_1LC1RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_487_07 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RB1RD_1RE1RD_1LA0RD_0LA1LE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_1LB1LD_1LE1LD_1RA0LD_0RA1RE_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_487_08 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1RC_0LE0LD_1RF0RG_1RE0RA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1LC_0RE0RD_1LF0LG_1LE0LA_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_487_09 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD1RB_1LE1RD_0LA0LE_0LG1LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_0LD1LB_1RE1LD_0RA0RE_0RG1RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_487_10 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RG_1LA1LE_0LE0RF_1LD1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0LG_1RA1RE_0RE0LF_1RD1RC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_487_11 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB0RE_0LF---_1LG1LA_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_487_12 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_---0LA_0LD1LG_1LA0LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_487_13 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_0LA0RD_1LG1LA_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_487_14 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_0LG0LA_0RB1LA_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_487_15 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD0RA_0LE0RC_1LA---_0LG1LE_0LB1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_487_16 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA0LD_1LE1LF_0RB---_1RD0LA_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_487_17 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA1LD_0LE1LB_0RB1LF_0RA---_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=11 *)
Lemma bec7_487_18 : ~halts (TM_from_str "1RB0LG_0LC1RG_1LA1LD_1LE1LC_1LF---_0LC0LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat C G A [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_487_19 : ~halts (TM_from_str "1RB0LG_0RC0RB_0LD1LF_1LE---_0LA1LC_1RB1LF_0LF1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_487_20 : ~halts (TM_from_str "1RB0LG_0RC1RC_0LD1RA_1LE---_1RF1RE_1LA0RE_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LC_0RD1LA_1RE---_1LF1LE_1RA0LE_0RA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_487_21 : ~halts (TM_from_str "1RB0LG_0RC1RF_0LD---_1LE0RE_1LA1LF_0RD0RB_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LF_0RD---_1RE0LE_1RA1RF_0LD0LB_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=01 d1=01 *)
Lemma bec7_487_22 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RE0LD_0LC0LA_0LF1RA_0RG---_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LE0RD_0RC0RA_0RF1LA_0LG---_0LB1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_487_23 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LE0LD_1LA0RD_0LG0LF_1RG---_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_487_24 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF1LD_0RB1LB_0RC1RA_0RE---_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
