(* BEC7_331.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 331) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_331_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LF1LE_0LF0LF_0RC0LG_---0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_331_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LE_1LF1LE_0LC0RA_1RA1LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_331_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LA0LE_1LC1LC_0LG0RD_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_331_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LA1LE_0LC1LE_0LG0RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_331_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LG1LE_0LC1LF_0LC0RA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_331_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_1LA1LE_0LF0LC_1LG0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_331_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RB_1RA0LE_1LF0RB_1LD0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_331_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG0LE_1RB1LF_1RG---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_331_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_1LF1LE_1LE0LA_0LE0LG_---1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_331_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_---1LE_1RD0LF_1LG0LE_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_331_10 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LA0RG_1RE1RD_1LF0RE_0LF0LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RA0LG_1LE1LD_1RF0LE_0RF0RA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_331_11 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RG_0LD0LA_1RF1RE_1LD0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LG_0RD0RA_1LF1LE_1RD0LF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_331_12 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1RG_0LD0LA_1RF1RE_1LD0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1LG_0RD0RA_1LF1LE_1RD0LF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_331_13 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1RG_0LD0LA_1RF1RE_1LD0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1LG_0RD0RA_1LF1LE_1RD0LF_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_331_14 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD1RG_1RE---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD1LG_1LE---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_331_15 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0LA_1LE---_0LE0LA_1RG1RF_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD0RA_1RE---_0RE0RA_1LG1LF_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_331_16 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LB---_1LE0RE_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0RB---_1RE0LE_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_331_17 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD---_1LA0RE_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0LD---_1RA0LE_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_331_18 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD---_1LA0RB_1LG0RF_0RE1LA_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_1LD---_1RA0LB_1RG0LF_0LE1RA_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_331_19 : ~halts (TM_from_str "1RB1LB_0LC0RA_1LF1LD_1LE---_0RE0RA_0LG0LC_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_331_20 : ~halts (TM_from_str "1RB1LB_0RC0LC_1LD1LC_0LE---_1RF0LE_0RF0RG_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_331_21 : ~halts (TM_from_str "1RB1LB_0RC1LA_1LD1LG_0LE1LF_0RE1RC_0LB---_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_331_22 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LC0LD_1RE1LD_1RF0RG_1RA1RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LB_0RC0RD_1LE1RD_1LF0LG_1LA1LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_331_23 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD1LC_0LE0RD_0RC1LA_0LB1RG_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_331_24 : ~halts (TM_from_str "1RB1LC_0LA0RG_1LD---_1LE1LA_1LF1LE_1RB0LE_0RB1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
