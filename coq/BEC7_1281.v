(* BEC7_1281.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1281) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1281_00 : ~halts (TM_from_str "1RB0LD_1LC1RF_---0LD_0LE1LG_1LA1LE_1LA0RF_1LE0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1281_01 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RC_1RE1RD_1LF0LE_1LA0LG_---1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1281_02 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RG_---1LC_1LB1RF_0LF0LE_1RB0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1281_03 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RG_0LA1LC_1RF1RE_---1RB_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LG_0RA1RC_1LF1LE_---1LB_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1281_04 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1LC_0LC1LE_1RC0LG_1LA0RF_---1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1281_05 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD1RC_1LA0RC_0LA1LD_1RG1LG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LF_1LD1LC_1RA0LC_0RA1RD_1LG1RG_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=0001 *)
Lemma bec7_1281_06 : ~halts (TM_from_str "1RB0LE_0LC1RG_1RD0LB_1LA0RF_1LC1LE_0RD0RE_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1281_07 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0LB_1LA1RC_1LD0LA_0RG1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0RB_1RA1LC_1RD0RA_0LG1LA_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1281_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RE_1RA---_1LA0LF_1LE1LC_0RB0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1281_09 : ~halts (TM_from_str "1RB0LE_1LC0RC_1LD1RC_---1RA_1RD0RF_1LG1RF_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_1RD1LC_---1LA_1LD0LF_1RG1LF_1RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1281_10 : ~halts (TM_from_str "1RB0LE_1LC1LD_1RF1LA_---0RA_1LB1LD_1RG1LF_0LC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1281_11 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD1RC_1LA0RC_0LA1LD_---1RG_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1LD1LC_1RA0LC_0RA1RD_---1LG_1RF1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1281_12 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB0RE_1RF1LG_0LE---_1LA0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1281_13 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1LA_1LC0LF_---1LG_1RB0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1281_14 : ~halts (TM_from_str "1RB0LE_1RC1LE_1LD0LF_1LA1RE_---1LB_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1281_15 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RD_1LA0RC_0LF0RF_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1281_16 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_1LE1LB_0RD---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1281_17 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_1LE1LE_0LC---_1LA0RE_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1281_18 : ~halts (TM_from_str "1RB0LF_0RC0LG_0RD1RA_0LE1RA_1RF---_1LB1RE_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RG_0LD1LA_0RE1LA_1LF---_1RB1LE_1RC0RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1281_19 : ~halts (TM_from_str "1RB0LF_0RC1RC_0LD1RA_1RE1RD_1LA0RD_0LG1LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LC_0RD1LA_1LE1LD_1RA0LD_0RG1RE_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1281_20 : ~halts (TM_from_str "1RB0LF_0RC1RC_1RD0RB_1LE1LD_1LA1LF_0LB0RG_---0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1281_21 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RG_1RE0RF_1LA---_0LA1LC_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LG_1LE0LF_1RA---_0RA1RC_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1281_22 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE1LA_0RB1LA_1LF0LG_1LA0RE_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_1281_23 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RA0LD_1RE0LD_0RE0RB_1LA1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1281_24 : ~halts (TM_from_str "1RB0LF_1LC1RA_1RD0LC_0RE0LC_1LB1RF_0RG0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_1LD0RC_0LE0RC_1RB1LF_0LG0LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
