(* BEC7_017.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 17) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_017_00 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RB_0LD1LE_1RF0LG_1RA1RE_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LB_0RD1RE_1LF0RG_1LA1LE_1LB1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_017_01 : ~halts (TM_from_str "1RB---_1LB1LC_1LD1LE_1LA0LB_1RF0LG_0RF0RG_0LE1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_017_02 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_1RF1RG_1RB1RF_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_1LF1LG_1LB1LF_0LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_017_03 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LC_1RA0LE_1LG0LF_0RC0RA_1RD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_017_04 : ~halts (TM_from_str "1RB---_1LC0RD_0RC1LA_0RE1LD_1LE1LF_0LG1LG_1RC0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_017_05 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RD_1LB0RD_1LA1LF_1RG0RG_0LC1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_017_06 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RD1LC_---1RE_0RF0RB_1RG0RA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1LD1RC_---1LE_0LF0LB_1LG0LA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_017_07 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RD_1LA1RE_1RF0RB_0RC1RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LD_1RA1LE_1LF0LB_0LC1LF_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_017_08 : ~halts (TM_from_str "1RB0LA_0RC1LE_1LD0RD_1LA1RE_1RD0LF_1LG0RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RE_1RD0LD_1RA1LE_1LD0RF_1RG0LE_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_017_09 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RG_1RA0RF_1LB0RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LG_1LA0LF_1RB0LG_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_017_10 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA1RB_1RB0RF_1RG---_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA1LB_1LB0LF_1LG---_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_017_11 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_1RG1RE_1RF0RC_1RB1RF_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_1LG1LE_1LF0LC_1LB1LF_1RB0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_017_12 : ~halts (TM_from_str "1RB0LB_1LC1LB_1RE0LD_0LC0LG_0RE0RF_1LA1RF_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_017_13 : ~halts (TM_from_str "1RB0LB_1LC1LD_---1LA_0LE1LD_1RF1LE_0RG0RF_1LC1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_017_14 : ~halts (TM_from_str "1RB0LD_1LC1LF_0LD1LC_1LE---_1LA0LC_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_017_15 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RA_1LF0RE_1RD0RE_0RC0LG_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RD0LA_1RF0LE_1LD0LE_0LC0RG_0RF0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_017_16 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RG_1LE0RD_1LC---_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_017_17 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD0RC_0LB0RC_1LG0LF_1LE---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_017_18 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD---_1LA0RF_0LA1LD_1RD1RF_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD---_1RA0LF_0RA1RD_1LD1LF_1LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_017_19 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RB1LD_1LE---_1LF1LC_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_017_20 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD1RA_1LE---_0LA1LD_0LG1LG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_017_21 : ~halts (TM_from_str "1RB0LF_0RC1LG_1RD0LB_1RE1LD_0LA0RE_1LC1LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_017_22 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LF1LD_1LE1LB_0RF---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_017_23 : ~halts (TM_from_str "1RB0LF_1RC0RD_1RD0RD_0RE0RF_1LF1RD_0LA0LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LD_1LD0LD_0LE0LF_1RF1LD_0RA0RG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_017_24 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RC_0RE0LD_0LC1RF_1LA1RG_0RE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
