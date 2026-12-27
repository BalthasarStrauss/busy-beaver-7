(* BEC7_1031.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1031) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1031_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1LE1LE_0LF1LA_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1031_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_0RC1LD_0LF0RD_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1031_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_1LA1LE_0LF1LA_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1031_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_1LF1LE_0LF1LA_0LG---_1RB0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1031_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_0LG1LE_0LF1LA_0LG---_1RB1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1031_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_1LF1LE_0LF1RB_1LG0LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1031_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RE_0LF1LC_0LA1RE_0RE1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1031_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LD_0LE0RA_1LF---_1LA1RG_0LC1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1031_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LG_1LC0LE_1LF---_1LA1LD_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1031_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_0LA1LE_1RD0LF_0RC1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1031_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LA0LE_1LC1LF_0RB---_0LE0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1031_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_1LA1LE_0LF0RD_1LD0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1031_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LF1LE_1LG1RC_1LF0LA_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1031_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LE_0LE1LD_1LA0RF_1LG1RF_---0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1031_14 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA0RG_0RE1RD_1LF1RE_0LA0LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RA0LG_0LE1LD_1RF1LE_0RA0RF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1031_15 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA1RG_0RE1RD_1LF1RE_0LA0LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RA1LG_0LE1LD_1RF1LE_0RA0RF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1031_16 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD0LA_0LE---_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD0RA_0RE---_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1031_17 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RE_1LB---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LE_1RB---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1031_18 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD---_---1RE_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD---_---1LE_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1031_19 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD---_0RE1RG_1LF1RE_0LA0LF_0RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD---_0LE1LG_1RF1LE_0RA0RF_0LE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1031_20 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD---_1LE0RD_0LE0LF_1RD1RG_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD---_1RE0LD_0RE0RF_1LD1LG_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1031_21 : ~halts (TM_from_str "1RB1LA_1RC1RE_0RD---_0LD0LA_1LF0RF_1RG1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_0LD---_0RD0RA_1RF0LF_1LG1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1031_22 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD---_1RE0RF_1LA0RG_0RE0LB_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD---_1LE0LF_1RA0LG_0LE0RB_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1031_23 : ~halts (TM_from_str "1RB1LB_0RC1LE_1LC1LD_0RD0LA_0RF1LE_1RD0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1031_24 : ~halts (TM_from_str "1RB1LB_1LC0LG_0LE1LD_0RA0LB_1RF0LE_0RF1RB_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
