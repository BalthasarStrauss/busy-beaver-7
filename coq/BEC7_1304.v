(* BEC7_1304.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1304) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1304_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LA1LE_0LC1LF_0LG0RA_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1304_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1RA1LE_0LC0RD_0LG0RA_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1304_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LA1LE_0LC1LF_1LC---_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1304_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_1RA1LE_0LF0RD_1LD0LG_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1304_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RA_0LG1LE_0LF1RC_0LD---_1RB1LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1304_05 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA0RC_1LE1LE_1LF1LG_1LB0LD_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1304_06 : ~halts (TM_from_str "1RB1LA_1RC0RD_0RD1RG_1RE1RD_1LF0RE_0LF0LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0LD1LG_1LE1LD_1RF0LE_0RF0RA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1304_07 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD---_0RE1RD_1LF1RG_0LA0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD---_0LE1LD_1RF1LG_0RA0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1304_08 : ~halts (TM_from_str "1RB1LA_1RC0RE_0LD1RG_0LD0LA_1RF1RE_1LD0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LE_0RD1LG_0RD0RA_1LF1LE_1RD0LF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1304_09 : ~halts (TM_from_str "1RB1LA_1RC1LB_0LD0RC_1RB1RE_1LF0LE_0RA0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1304_10 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1LB0LE_1LF0LG_1LD---_0RE1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1304_11 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1LB0LE_1LF0LG_1LD---_0RE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1304_12 : ~halts (TM_from_str "1RB1LA_1RC1RC_1LD0RG_1RE1RD_1LF0RE_0LF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LC_1RD0LG_1LE1LD_1RF0LE_0RF0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1304_13 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD0RC_1RE0RG_1LF1RE_0LA0LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD0LC_1LE0LG_1RF1LE_0RA0RF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1304_14 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD1RB_0RE0LD_1LC1RE_1RG1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LF_1RD1LB_0LE0RD_1RC1LE_1LG1LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1304_15 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RD_0LF1RB_1LG1LF_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1304_16 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD---_1LA0LC_1RF1LE_0RG0RF_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1304_17 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RF1LD_1RE0LD_0RE1LA_1RD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1304_18 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LG0LD_1LA---_1LF1RG_0RA0LF_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_0RG0RD_1RA---_1RF1LG_0LA0RF_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1304_19 : ~halts (TM_from_str "1RB1LC_1LC1RA_1LA0LD_0RE0LC_1RE0RF_1RA0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LA_1RA0RD_0LE0RC_1LE0LF_1LA0LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1304_20 : ~halts (TM_from_str "1RB1LC_1RC---_0LD0RG_1LE0LA_1LF1LE_1RC0LE_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1304_21 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LA0LC_1RG1RE_0RF---_1RG0RD_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RD_1RA0RC_1LG1LE_0LF---_1LG0LD_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1304_22 : ~halts (TM_from_str "1RB1LC_1RC0LE_1LD0RF_1RB1LA_1LB1LE_0RG1RB_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1304_23 : ~halts (TM_from_str "1RB1LC_1RC0LG_0LD0RF_1LE0LA_1LB---_0RC1RB_1LB1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1304_24 : ~halts (TM_from_str "1RB1LC_1RC1RA_1RD0LA_1RE0LF_1LB---_1RG1LF_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
