(* BEC7_244.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 244) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_244_00 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE1LG_0RE0RB_1RE0LF_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_244_01 : ~halts (TM_from_str "1RB1LA_1LC1LG_1LF0LD_0RE---_0RE0RB_1LA0LA_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_244_02 : ~halts (TM_from_str "1RB1LA_1LC1RB_1LD0LC_0RE1RG_0RF1RD_0LA0RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LB_1RD0RC_0LE1LG_0LF1LD_0RA0LA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_244_03 : ~halts (TM_from_str "1RB1LA_1LC1RC_0LA0RD_0RE1RD_1RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LC_0RA0LD_0LE1LD_1LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_244_04 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RD0LC_0RD0RE_1LE0LA_---0RG_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_244_05 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD1RC_1LE0RD_0LE0LA_1RG1RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RF_1LD1LC_1RE0LD_0RE0RA_1LG1LF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_244_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1LA_0LF1RG_1RD1LE_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_244_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RB_1LA1LF_0RF0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_244_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RD_1LG0LF_1LE0RG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_244_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF1LE_1RB1LA_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_244_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF1RE_1LE1LA_0LG---_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_244_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LG1RE_0LF0RA_0RB1LC_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_244_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RC_1LE0RC_0LF1RB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_244_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1LB1LE_0LF1RA_0LG---_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_244_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_0LG1LC_1LF1RA_1LA---_1RF1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_244_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RF_0LE1LD_1RA0LF_0LG1LE_---0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_244_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD1RF_1LD1LE_---0LA_0RG0RF_1LG0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_244_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RE_1LF1LE_0LD1RC_1LG0RE_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_244_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_0LE1LD_1LF0LG_1RA1LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_244_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_1RD1LF_0LE1LD_1RB1LC_0LG1LA_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_244_20 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LA1RG_0RE1RD_1LF1RE_0LA0LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RA1LG_0LE1LD_1RF1LE_0RA0RF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_244_21 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1LE_1LE---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1RE_1RE---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_244_22 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LD1RE_0LB0LA_1LF---_1RG1LF_1RD0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_244_23 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LA---_0RA1RE_1LF0RG_0LF1LA_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0RA---_0LA1LE_1RF0LG_0RF1RA_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_244_24 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0RG_1LE0RD_0LE0LA_0RE0RC_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_1LD0LG_1RE0LD_0RE0RA_0LE0LC_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
