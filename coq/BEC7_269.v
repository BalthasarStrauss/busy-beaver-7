(* BEC7_269.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 269) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_269_00 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0LA_1LE1LA_1RF1LE_1RG0RF_0LC1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_269_01 : ~halts (TM_from_str "1RB0LC_1RC1LF_0LD1LA_1RF1LE_---0LA_1RG1LF_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_269_02 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LA1LD_1LA0RE_1RD1RF_1RD0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LE_0RA1RD_1RA0LE_1LD1LF_1LD0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_269_03 : ~halts (TM_from_str "1RB0LC_1RC1RE_1RD0LD_1LE0RD_0LF1LE_1RC1LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_269_04 : ~halts (TM_from_str "1RB0LD_0LC0RB_1RA1LA_1RG0LE_1LF1LD_0RB---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_269_05 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RC_1RA0RE_1RF1LG_1LG1RE_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD1LC_1LA0LE_1LF1RG_1RG1LE_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_269_06 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0LC_1RE1LC_0LF0RE_1LA1RB_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_269_07 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LA---_1RE1LD_1LC0LF_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_269_08 : ~halts (TM_from_str "1RB0LD_1LC0LB_0RC1RD_0RE0LA_1RF0RG_1LB1RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RB_0LC1LD_0LE0RA_1LF0LG_1RB1LF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_269_09 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RC1LB_1LE---_1LF0LD_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_269_10 : ~halts (TM_from_str "1RB0LD_1LC0RB_0LD1LC_1RA1LE_1RD1LF_1LC0LG_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_269_11 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RD_0RC1LE_1LA0LG_1LB0LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_269_12 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD1LF_1LA1LB_---0LB_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_269_13 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1LG_1LA1LE_1LA1LC_0RB1RA_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_269_14 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RC_---1RE_1RF1LF_1LG0LF_1LA0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_269_15 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RG_1LE0RD_0LE1LF_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0LG_1RE0LD_0RE1RF_1LB0LA_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_269_16 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LG0LF_0RE1LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_269_17 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA1LD_1LC1LB_1LA0LE_0RB1RG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_269_18 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LB0LD_1LE---_1RF1LE_1LA0RF_0LE0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_269_19 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RE_1LB1RD_0RG0RF_1RC0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RB_1RD1LE_1RB1LD_0LG0LF_1LC0LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_269_20 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD0RF_1LE1RG_0LA1LA_1LG---_1RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_0LD0LF_1RE1LG_0RA1RA_1RG---_1LD0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_269_21 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0LB_1LA1RC_1LD0LA_0RG1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0RB_1RA1LC_1RD0RA_0LG1LA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_269_22 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD---_1LE0RC_0LE0LF_0RG1RB_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_0LD---_1RE0LC_0RE0RF_0LG1LB_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_269_23 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LF_1LA1RC_1LD0LA_---0RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0RF_1RA1LC_1RD0RA_---0LB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_269_24 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0RF_1LA1RC_1LD0LE_0LF0RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0LF_1RA1LC_1RD0RE_0RF0LB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
