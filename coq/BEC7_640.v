(* BEC7_640.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 640) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_640_00 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RE0LD_1RF---_1LG0LG_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LE0RD_1LF---_1RG0RG_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_640_01 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RG_1LE1LA_1LF1LE_1RC0LE_0RC1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_640_02 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD1RC_1RB0RF_1LA---_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD1LC_1LB0LF_1RA---_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_640_03 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LA0LG_1RE1LD_0RF0RE_0LA0RB_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_640_04 : ~halts (TM_from_str "1RB1LC_1LA0LF_0LD0RB_1RE1RG_0RF1RD_0LA0RE_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_640_05 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RB0LC_0RF1RE_1LF1RG_1RB1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1LB0RC_0LF1LE_1RF1LG_1LB1LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_640_06 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LA0LC_1RE0RB_1RF1RB_---1LG_1LC0LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_640_07 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LA0LC_1RE0RD_0RF1RB_0LG1LF_---1LB") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_640_08 : ~halts (TM_from_str "1RB1LC_1LC1RB_1LD0LC_0RE1RA_0RF1RE_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LB_1RD0RC_0LE1LA_0LF1LE_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_640_09 : ~halts (TM_from_str "1RB1LC_1LC1RB_1LD0LC_0RE1RA_0RF1RE_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LB_1RD0RC_0LE1LA_0LF1LE_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=001 *)
Lemma bec7_640_10 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1RG_1LA0LE_1LD0LF_0LD---_0RB0RD") c0.
Proof. solve_bec7_vm 1000%N 4%nat C B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_640_11 : ~halts (TM_from_str "1RB1LD_0LB1LC_1RD0RE_1RF1RE_0RC0LG_1LB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1RC_1LD0LE_1LF1LE_0LC0RG_1RB0LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_640_12 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LA0RC_1LF1LE_0LB---_1LG0RG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_640_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_0LB1RF_0RG---_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_0RB1LF_0LG---_1RE1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_640_14 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_1RF0RE_0RG0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_1LF0LE_0LG0RD_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_640_15 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LA0LF_---1LE_0RE0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_640_16 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RG0LE_1LA0LF_---1LE_0RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_640_17 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LA0LE_0LF1LG_0RB1LC_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_640_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LB0LE_1LA0LF_---1LG_0RA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_640_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LB0LE_1LD0LF_---1LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_640_20 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RB0LE_0LF1LG_0RB0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_640_21 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA1LF_1RE0LD_0LB0RC_1RF0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA1RF_1LE0RD_0RB0LC_1LF0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_640_22 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RB1LD_1RA1LG_1LA1RF_---0RG_1LC0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_640_23 : ~halts (TM_from_str "1RB1LE_0RC---_1LC0RD_1RF0RA_1RF0LE_1RG1RD_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RC0LD_1LF0LA_1LF0RE_1LG1LD_0RA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_640_24 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LE_1LC0LE_1LA1LF_0LG0RF_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
