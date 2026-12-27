(* BEC7_1839.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1839) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1839_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LA1LE_0LC0LF_0RE---_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1839_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RB_1RA0LE_1LF1RF_1LD0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1839_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LE0RC_1LF0RE_1LF0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1839_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LE1LE_1LF1RC_1LF0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1839_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG0LE_0RG0LF_1RG---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1839_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RA_0LG1LE_0LF1LA_0LD---_1RB1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1839_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RC_0LF0LE_1LG0LF_1LA0RC_---1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1839_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1RD0RF_1LE1LD_---0LA_1LG1RF_0LE0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1839_08 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA0RC_1RF1LE_1LF---_1LB0LG_0LD0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1839_09 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LB1RG_0RE1RD_1LF1RE_0LA0LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RB1LG_0LE1LD_1RF1LE_0RA0RF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1839_10 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD0LC_0LA1RE_0RF1RD_0RG---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD0RC_0RA1LE_0LF1LD_0LG---_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1839_11 : ~halts (TM_from_str "1RB1LA_1RC0RD_1RD---_0RE1RD_1LF1RG_0LA0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1LD---_0LE1LD_1RF1LG_0RA0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1839_12 : ~halts (TM_from_str "1RB1LA_1RC0RF_0RD1RF_1RE---_0LA0LE_0RG1RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LF_0LD1LF_1LE---_0RA0RE_0LG1LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1839_13 : ~halts (TM_from_str "1RB1LA_1RC1LB_1RD0RG_1RE1RD_1LF0RE_0LF0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1RB_1LD0LG_1LE1LD_1RF0LE_0RF0RA_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1839_14 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1LB0LE_1RA1LF_1LD1LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1839_15 : ~halts (TM_from_str "1RB1LA_1RC1RC_0RD0RG_1RE0LB_1LF1RE_1LA0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_0LD0LG_1LE0RB_1RF1LE_1RA0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1839_16 : ~halts (TM_from_str "1RB1LA_1RC1RC_1LD0RG_0RE1RD_1LF1RE_0LA0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1RD0LG_0LE1LD_1RF1LE_0RA0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1839_17 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LC0LA_1RE0RG_1RF---_1LC0RF_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_0RC0RA_1LE0LG_1LF---_1RC0LF_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1839_18 : ~halts (TM_from_str "1RB1LA_1RC1RG_1LD---_0RE1RD_1LF1RE_0LA0LF_1RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LG_1RD---_0LE1LD_1RF1LE_0RA0RF_1LD0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=100 *)
Lemma bec7_1839_19 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA1RC_1RE1RB_1LF1RB_0LG0LE_---0LA") c0.
Proof. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [1;1;0] [1;0;0] [1;0;1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1839_20 : ~halts (TM_from_str "1RB1LB_0RC1LA_1LD0RF_1LE1RD_1RB0LE_---0RG_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1RA_1RD0LF_1RE1LD_1LB0RE_---0LG_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1839_21 : ~halts (TM_from_str "1RB1LB_1LA0RC_0LD0RB_1LE0LF_0RA1LC_---1LG_1RF1LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1839_22 : ~halts (TM_from_str "1RB1LB_1LC---_0LD1LC_1RE0LC_0RF0RA_1LD0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC---_0RD1RC_1LE0RC_0LF0LA_1RD0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1839_23 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD0RG_0RE1RG_1LF0RE_0LF0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD0LG_0LE1LG_1RF0LE_0RF0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1839_24 : ~halts (TM_from_str "1RB1LB_1RC0RE_0RD1RC_1LA1RG_1LF1RE_1LB0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LE_0LD1LC_1RA1LG_1RF1LE_1RB0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
