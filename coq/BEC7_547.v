(* BEC7_547.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 547) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_547_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1LE1LC_1LF0RF_0LA0LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_547_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RG_0LF1LE_0LD1LA_1RB1LD_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_547_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD---_0LE1LA_1LF0LE_1RA0LG_0LE0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_547_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RA_0LE0LE_1LF0LG_1LA1LD_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_547_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD1RB_0LE0LC_1LF0LE_1LG1LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_547_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LA0LE_0RF0RC_0LG0RD_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_547_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LA0LE_1LC0RF_1RB---_0LE0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_547_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LA1LE_0LC0LF_1LD---_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_547_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1RA0LE_0RF1LF_1LG---_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_547_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1RA1LE_0LC1LF_0LC---_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_547_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RD_---0LE_1RF1LE_0RG0LA_1LC0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_547_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LA_0LA0LE_0LF1LC_0LG---_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_547_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_0LE1LD_1LF0LE_1LA0LG_---0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_547_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RF_1LA1LE_0LG0RC_---0LB_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_547_14 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD0RG_0RE1RD_1LF1RE_0LA0LF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD0LG_0LE1LD_1RF1LE_0RA0RF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_547_15 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LB---_0RE1RD_1LF0RE_0LF1LG_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RB---_0LE1LD_1RF0LE_0RF1RG_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_547_16 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD1LF_0RE1RD_1RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD1RF_0LE1LD_1LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_547_17 : ~halts (TM_from_str "1RB1LA_1RC0RF_0LC1RD_1RE---_0LE0LA_1RG1RF_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_0RC1LD_1LE---_0RE0RA_1LG1LF_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_547_18 : ~halts (TM_from_str "1RB1LA_1RC0RF_0RD1LF_0LE---_0LE0LA_1RG1RF_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_0LD1RF_0RE---_0RE0RA_1LG1LF_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_547_19 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD---_0RE---_1LF0RE_0LF0LA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD---_0LE---_1RF0LE_0RF0RA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_547_20 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0RD_0RE1RD_1LF1RE_0LG0LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1LD0LD_0LE1LD_1RF1LE_0RG0RF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_547_21 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD1RC_1LE1RD_0LA0LE_---0LG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_0LD1LC_1RE1LD_0RA0RE_---0RG_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_547_22 : ~halts (TM_from_str "1RB1LB_1LA0LC_1RE0LD_0LC---_1RF0RE_1LA1LG_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_547_23 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD0RG_0RE1RG_1LF1RE_0LB0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD0LG_0LE1LG_1RF1LE_0RB0RF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_547_24 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0RC_1LE0LG_1LF1LB_1RC1LF_---1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
