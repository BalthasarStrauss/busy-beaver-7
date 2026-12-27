(* BEC7_519.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 519) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=11 *)
Lemma bec7_519_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RG_1LE1RF_0LA1LA_1RD0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LG_1RE1LF_0RA1RA_1LD0LD_0RA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_519_01 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0RC_1LA0RC_1LF0RA_1LA0LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_519_02 : ~halts (TM_from_str "1RB0LE_1RC1RC_1LD0RD_1LE1RD_---0RF_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LC_1RD0LD_1RE1LD_---0LF_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_519_03 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1RC_1LA0RC_0LA1LD_---1RG_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD1LC_1RA0LC_0RA1RD_---1LG_1RF1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=01 d1=01 *)
Lemma bec7_519_04 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0LA_1LA0RC_0LA1LF_0RD1LA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0RA_1RA0LC_0RA1RF_0LD1RA_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_519_05 : ~halts (TM_from_str "1RB0LF_0LC0LF_0LD1LB_1LE1RB_1RD---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_519_06 : ~halts (TM_from_str "1RB0LF_0LC0LF_0LD1RC_1LE1LB_0LF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_519_07 : ~halts (TM_from_str "1RB0LF_0RC0LF_1RD1LC_1RE1LD_0LA0RE_0LB1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_519_08 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LC_1RA1LE_1RA0RA_0LE1LG_1RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_519_09 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD1LB_1LE0LA_1RF---_1LA1LF_0RB1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_519_10 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LE1LD_0LE---_0LF1LC_1LA1RG_0RB1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=10 d1=01 *)
Lemma bec7_519_11 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RD0LC_1LB1RE_---1RF_0RG0LE_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_0LD0RC_1RB1LE_---1LF_0LG0RE_1LA0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_519_12 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LC_0LE0RD_1RC1LA_1LE0LG_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_519_13 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD1RF_1LA1RE_1RD0LF_0RB0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_0RD1LF_1RA1LE_1LD0RF_0LB0RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E F E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_519_14 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD0RA_1LE1RD_1LF0LE_1RC0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD0LA_1RE1LD_1RF0RE_1LC0RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_519_15 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0RG_1LE0RD_0LE0LA_1LA0RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LA_1LD0LG_1RE0LD_0RE0RA_1RA0LB_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_519_16 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1LA1LA_1RF---_1LB0RF_0RC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_519_17 : ~halts (TM_from_str "1RB0LG_1LC---_1LD1RC_1LE0LD_1RF0LE_0RG0RA_1RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_1RD1LC_1RE0RD_1LF0RE_0LG0LA_1LG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_519_18 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA1LD_0LB0LF_0RB1RA_1RG---_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_519_19 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RG1LD_1LE1LB_1RF---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_519_20 : ~halts (TM_from_str "1RB0LG_1LC1LB_1RD0RC_1RE1RC_1RF0LF_1LA1LE_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_519_21 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LD1RC_1LA0LD_0RF1LD_1RA0RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RD1LC_1RA0RD_0LF1RD_1LA0LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_519_22 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RG1LE_---0LF_1RD0LG_1RC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_519_23 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1LD_0LF1LA_1RA1LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_519_24 : ~halts (TM_from_str "1RB0LG_1RC1LF_1RD0RC_0LE1RC_1LA1LE_1LB0LF_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F C D [0] [1] [0;1] [1;1] 5000%N. Qed.
