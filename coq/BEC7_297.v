(* BEC7_297.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 297) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_297_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_---1LE_0LF1RB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_297_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_0LE1LD_1LF0LE_1RA1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_297_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_1RC1LD_0LF0RC_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_297_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_1RD1LB_---0LF_1RA0LG_0LC1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_297_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RA_1LF0LE_0RG0LF_1LA0RG_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_297_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RF_1LE0LG_1RF1LD_1LA1LC_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_297_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LC1RD_1RC1RE_1LF---_0LD0LG_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_297_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_0LF1LE_0LG1LD_1RB---_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_297_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1RA1LE_0LC0LC_0LG0RA_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_297_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1RD1LE_0LC1LA_0LG0RA_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_297_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LE1RE_1LA1LF_---1LG_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_297_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_1LA1LE_1RD0LF_1LD0LG_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_297_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_1RA1LE_1RG0LF_1LD0LE_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_297_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RC_---1LE_0LA0LF_1RG1LF_1LF0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_297_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RG_1LA1LE_0LF0RA_1LC0LF_---0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_297_15 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RG_1LE0RD_0LE0LA_1RD1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD0LG_1RE0LD_0RE0RA_1LD1LF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_297_16 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD1RC_1LE0RD_0LE0LA_1RG0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD1LC_1RE0LD_0RE0RA_1LG0RF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_297_17 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0LE_1LA0RG_1LC1LF_---1LC_0RD0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_297_18 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD1RC_1RE---_1LF0RC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_1LD1LC_1LE---_1RF0LC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_297_19 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD1RG_1LE1RD_0LA0LE_---0RC_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_0LD1LG_1RE1LD_0RA0RE_---0LC_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_297_20 : ~halts (TM_from_str "1RB1LC_0LA0RA_0LD1LA_1LE0LG_1RF1LE_0RC0RF_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_297_21 : ~halts (TM_from_str "1RB1LC_0LA1RA_0RD0LE_---1LE_1LF0LD_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_297_22 : ~halts (TM_from_str "1RB1LC_0LC1RD_0LC1LA_1RE0RE_0RF1RE_0RG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LD_0RC1RA_1LE0LE_0LF1LE_0LG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_297_23 : ~halts (TM_from_str "1RB1LC_0RC0LD_0RD0RG_1LD0LE_0LF0LC_1RB---_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_0LD0LG_1RD0RE_0RF0RC_1LB---_0LB1LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A E (@nil Sym) (@nil Sym) [0;1;1;1] [0;0;1;1] [1;0;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_297_24 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0LF_1LE---_1LA0LA_1RA1LE_1LF0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat C G G (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.
