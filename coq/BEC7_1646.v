(* BEC7_1646.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1646) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1646_00 : ~halts (TM_from_str "1RB0LF_1LC1RA_0LD0LC_1RE0RB_0LA---_1RG1RF_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_0RD0RC_1LE0LB_0RA---_1LG1LF_0LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=0001 *)
Lemma bec7_1646_01 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RG_1RE0RG_1LA0RB_0LA1RE_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_0LD1LG_1LE0LG_1RA0LB_0RA1LE_0LB0RE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1646_02 : ~halts (TM_from_str "1RB0LF_1RC0RD_1RD1LD_0RE1RB_1LF1RD_0LA0LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LD_1LD1RD_0LE1LB_1RF1LD_0RA0RG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1646_03 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_1LE1RD_1RD1LA_0LG1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1646_04 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_1LE1RD_1RD1LA_0LG1LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1646_05 : ~halts (TM_from_str "1RB0LF_1RC1LG_0LD---_1LA1RE_0RF0LC_1RD0RE_0LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F E [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1646_06 : ~halts (TM_from_str "1RB0LG_0RC0LB_1LD1RE_1LB1RD_---0RF_1RD1RA_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RB_1RD1LE_1RB1LD_---0LF_1LD1LA_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1646_07 : ~halts (TM_from_str "1RB0LG_1LC0LE_---1LD_1LA0RG_1RF1LE_1RB0RF_0RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1646_08 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LC_1RA1LE_1RD1LF_1LC0LA_1RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1646_09 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE0RD_0RB1RD_---1LF_1RD0LA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1646_10 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE1LD_1LB0RC_1RD---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1646_11 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RD1LB_1RA0RD_1LF0LG_1RE0LE_---1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1646_12 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LD1RC_1LA0LD_0RF0LE_1RA0RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RD1LC_1RA0RD_0LF0RE_1LA0LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1646_13 : ~halts (TM_from_str "1RB0LG_1RC---_0LD0RC_0RF1LE_0LA0LB_1RC1LF_0LF1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1646_14 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB0LE_1RF0LD_1LA---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1646_15 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF0LF_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1646_16 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF0RD_1LA0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1646_17 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF0RF_0RB0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1646_18 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RB1LE_0LA0LF_1LD1RE_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1646_19 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RB1LE_1RB0LF_1RC0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1646_20 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD---_1LA0LE_0RF1LD_0LC0RE_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1646_21 : ~halts (TM_from_str "1RB0LG_1RC1RG_1RD1RB_0RE---_1LF0RE_0LF0LA_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LG_1LD1LB_0LE---_1RF0LE_0RF0RA_0LC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1646_22 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LF0LD_1LE1LB_0LC0RG_1RA1LC_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1646_23 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LF1RD_0LE0LB_1LF1LD_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1646_24 : ~halts (TM_from_str "1RB0RA_0LC1LG_0LF1LD_0LE0RF_0LF---_1RA1LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.
