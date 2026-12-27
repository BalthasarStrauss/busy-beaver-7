(* BEC7_583.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 583) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_583_00 : ~halts (TM_from_str "1RB0RA_1RC0LE_0LC1LD_1LF0LE_0LB0RG_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_583_01 : ~halts (TM_from_str "1RB0RA_1RC0LF_1RD0RE_1LE0LG_1RA1LF_1LE0LD_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=10 *)
Lemma bec7_583_02 : ~halts (TM_from_str "1RB0RA_1RC1LD_0LD1RA_1RE1LD_1LG1LF_1LE0LF_0RC---") c0.
Proof. solve_bec7_vm 1000%N 4%nat E A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_583_03 : ~halts (TM_from_str "1RB0RA_1RC1RA_1RD0LD_1LE1LC_1LF1RC_1LA1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_583_04 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD0LE_1RA1LC_1LC0LA_0RG0RA_---0RC") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_583_05 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD1LE_0LC0RA_1LC0LF_1LE0LD_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_583_06 : ~halts (TM_from_str "1RB0RB_0RC1RB_1RD1RG_1LE1RD_0LF0LE_1RA1LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1LD1LG_1RE1LD_0RF0RE_1LA1RF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=0 d1=01 *)
Lemma bec7_583_07 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RE0LD_0LC0LG_1LB1RF_1RB1RC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LA_1LE0RD_0RC0RG_1RB1LF_1LB1LC_---1RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_583_08 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LC0LD_1LE0LC_1RF0RG_0RB0RE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RC0RD_1RE0RC_1LF0LG_0LB0LE_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_583_09 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RF0RD_1LE1RD_0LC0LE_1RA1LG_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_1LF0LD_1RE1LD_0RC0RE_1LA1RG_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_583_10 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RF1RD_1LE0RD_0LE0LC_1RA1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_1LF1LD_1RE0LD_0RE0RC_1LA1LG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_583_11 : ~halts (TM_from_str "1RB0RB_1RC0LB_0RD0RE_1LE1RF_1LB0LA_---1RG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RB_0LD0LE_1RE1LF_1RB0RA_---1LG_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=0001 *)
Lemma bec7_583_12 : ~halts (TM_from_str "1RB0RB_1RC1LF_1RD0RA_1LE1RA_1LB0LE_0LB0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_1LD0LA_1RE1LA_1RB0RE_0RB0RG_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A E E (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_583_13 : ~halts (TM_from_str "1RB0RC_0LA0RA_1RD1LG_1RE---_1LF1RE_0LG0LF_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LA_1LD1RG_1LE---_1RF1LE_0RG0RF_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_583_14 : ~halts (TM_from_str "1RB0RC_0LC0RB_1LF1LD_1LE0RA_1LA0LE_1RD1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_583_15 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD1RC_1LA0LD_0RF1RF_0LG1RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD1LC_1RA0RD_0LF1LF_0RG1LF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_583_16 : ~halts (TM_from_str "1RB0RC_0RC0RG_0RD1RC_1LE1RD_0LF0LE_1RA1LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LG_0LD1LC_1RE1LD_0RF0RE_1LA1RF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_583_17 : ~halts (TM_from_str "1RB0RC_1LC0RB_0LC0LD_1RE1LD_1RA1RF_1LA0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LB_0RC0RD_1LE1RD_1LA1LF_1RA0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_583_18 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RD0LC_1RE0RC_0LF0RB_1LD1LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LD0RC_1LE0LC_0RF0LB_1RD1RG_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_583_19 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RE0LD_1LB0LD_1RA0RF_0LC0RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LE0RD_1RB0RD_1LA0LF_0RC0LG_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_583_20 : ~halts (TM_from_str "1RB0RC_1RC---_0LD0RA_0LE1LE_1LF1LC_1LG0LA_1RA0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_583_21 : ~halts (TM_from_str "1RB0RC_1RC1LB_0LD0RC_1RB1LE_1RA0LF_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_583_22 : ~halts (TM_from_str "1RB0RC_1RC1LC_0LD0RA_0LE1LB_1LF0RG_0RD1LE_---0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_583_23 : ~halts (TM_from_str "1RB0RC_1RC1LF_0LD0RA_0LF1LE_---1LC_1LB1RG_---0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_583_24 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RG_1LE0RF_1RC0LE_1RB0LA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LG_1RE0LF_1LC0RE_1LB0RA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.
