(* BEC7_1487.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1487) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1487_00 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0LF_0LE1LG_1RC1LE_1RB1LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1487_01 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RC_1RD1LE_---0RF_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LB_1RD1LC_1LD1RE_---0LF_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1487_02 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA0LB_1LA0RE_1RG0RF_1RE---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA0RB_1RA0LE_1LG0LF_1LE---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1487_03 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LD_1RE1LG_1RF0RE_1LB0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RD_1LE1RG_1LF0LE_1RB0RA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1487_04 : ~halts (TM_from_str "1RB1RD_1LC1RC_0RF1LA_1LE0RD_0LE0LC_1RG---_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LC_0LF1RA_1RE0LD_0RE0RC_1LG---_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1487_05 : ~halts (TM_from_str "1RB1RD_1RC---_0LD1LE_1RF0LC_1LD0RG_1LE1RA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_0RD1RE_1LF0RC_1RD0LG_1RE1LA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1487_06 : ~halts (TM_from_str "1RB1RD_1RC---_0RD---_1LE0RA_1LF1RE_0LG0LF_0RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_0LD---_1RE0LA_1RF1LE_0RG0RF_0LB1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1487_07 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0RA_1LE1RD_1RB0RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_1LD0LA_1RE1LD_1LB0LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1487_08 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LA1RG_0LB1LE_1LB0RF_1RE1RF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RD_1RA1LG_0RB1RE_1RB0LF_1LE1LF_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1487_09 : ~halts (TM_from_str "1RB1RD_1RC0RD_1LA---_0RE1RD_1LF1RE_0LG0LF_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LD_1RA---_0LE1LD_1RF1LE_0RG0RF_1LB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1487_10 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE1LF_1RB0LD_1LE0LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1487_11 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1RG_0LE1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1LG_0RE1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1487_12 : ~halts (TM_from_str "1RB1RD_1RC1RG_0LA0RC_1LE0LD_1LB0LF_---1LD_1RC1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1487_13 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LA0RB_---1LE_1LC0LF_0LE0RF_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LG_1RA0LB_---1RE_1RC0RF_0RE0LF_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1487_14 : ~halts (TM_from_str "1RB1RE_0LC1LD_1RA0LB_1LC0RE_1RD1RF_0LA1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RD_1LA0RB_1RC0LE_1LD1LF_0RA1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1487_15 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RA0LD_0LC1LB_1RB1RF_0RG---_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1LA0RD_0RC1RB_1LB1LF_0LG---_0RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_1487_16 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_0LC1LC_0RF---_0RA1RG_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1LA0RD_0RC1RC_0LF---_0LA1LG_1LF1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1487_17 : ~halts (TM_from_str "1RB1RE_1LC1LB_0LD0LC_1RE1LC_0RF0RG_1RA0RE_---0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat C F A [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1487_18 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LD0LC_0RE0LG_1RF---_1LD1RE_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_0RD0RC_0LE0RG_1LF---_1RD1LE_1LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1487_19 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1LE1LC_0RF0RA_1LD1RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1RE1RC_0LF0LA_1RD1LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1487_20 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RG_1LA---_1LF0RE_0LF0LA_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LG_1RA---_1RF0LE_0RF0RA_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1487_21 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1RB_1LE0LE_0RF0LD_1LA1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD1LB_1RE0RE_0LF0RD_1RA1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1487_22 : ~halts (TM_from_str "1RB1RE_1RC1RD_0RD---_1LA0RG_1LF0RE_0LF0LG_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LD_0LD---_1RA0LG_1RF0LE_0RF0RG_0RC0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1487_23 : ~halts (TM_from_str "1RB1RE_1RC1RD_1RD0RB_0RE1RG_1LF0RE_0LF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LD_1LD0LB_0LE1LG_1RF0LE_0RF0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1487_24 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD0RF_0RF0LE_0LD1LC_1RC1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD0LF_0LF0RE_0RD1RC_1LC1LB_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E D [0] [0] [0;1] [0;1] 5000%N. Qed.
