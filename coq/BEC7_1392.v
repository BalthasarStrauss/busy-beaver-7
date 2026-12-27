(* BEC7_1392.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1392) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1392_00 : ~halts (TM_from_str "1RB0LD_1RC1LB_0RD0RC_0LE1RG_1LF1LB_0LA1LF_0LE---") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1392_01 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD1RG_1LE0RD_0LB1LE_---0LC_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1392_02 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1LF1RF_1RB1RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1RF1LF_1LB1LG_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1392_03 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_0LA1LC_1RC1RF_1RG---_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_0RA1RC_1LC1LF_1LG---_1LC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1392_04 : ~halts (TM_from_str "1RB0LE_0LC1RD_---1LA_1LA0RD_0LG1LF_1RG0LB_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1392_05 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1LC_1LE0LE_1LA0LG_0RB1RA_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1392_06 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1LD_1LE1LB_1LA0LG_0RB1RA_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1392_07 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1RG_1LE1RC_0LA0RF_1LD1RD_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD1LG_1RE1LC_0RA0LF_1RD1LD_0LD1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1392_08 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LB_1RC1LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1392_09 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LA_0LF0LG_1LA0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1392_10 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_1LE0LA_0LF0LG_1RE1LA_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1392_11 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0RC_0RF0LE_---1LF_1LA0LG_1RB0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1392_12 : ~halts (TM_from_str "1RB0LE_1RC1LB_1LD0RC_1RA0LE_1LF0RB_1LA0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1392_13 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0RC_1LA0RC_1LF1RA_1LA0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1392_14 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LE1RD_0RB0RA_1LA1LE_1LA0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1392_15 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LD0LB_1LA1LD_1LA0RE_0LG1LC_1LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1392_16 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RB_1RE0RG_0RF0RG_1LF0LA_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD1LB_1LE0LG_0LF0LG_1RF0RA_1LD0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1392_17 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0RE_1LE1LB_1RC0LA_0LA0LG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0LE_1RE1RB_1LC0RA_0RA0RG_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1392_18 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD0LF_0LB0RD_0LC1LG_1LA---_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1392_19 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA1LC_0LE0RD_1RB1LF_0LB0LG_---1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat C D C [1;0] [0;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1392_20 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LC1LD_1RD1RE_0RG0LF_---0RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0RC1RD_1LD1LE_0LG0RF_---0LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1392_21 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE1RB_0RB1RA_1LF---_1LA0LG_0RE0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1392_22 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RD1LC_1RA0LE_0RB0LC_1LA1LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1392_23 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RD1LB_0LF0RE_0RC0RD_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1392_24 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LA1LD_1LA0LC_1LB0RF_0RE0LG_1RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.
