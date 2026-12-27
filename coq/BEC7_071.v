(* BEC7_071.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 71) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_071_00 : ~halts (TM_from_str "1RB1LD_1RC---_1LA0RD_1LE1RD_1RB1RF_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_1RA0LD_1RE1LD_1LB1LF_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_071_01 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RG_1LA1LE_0LB---_1LB1RE_0RC0RD") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_071_02 : ~halts (TM_from_str "1RB1LD_1RC0LG_1RD1LC_1RE0RD_0LA1LF_0LB0RE_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_071_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1RB_1LE1LB_---0LF_1LG0LF_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_071_04 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LF0RD_1LA1LE_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_071_05 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RG0LE_1LA0LF_---1LE_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_071_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LA0LE_0LF1LG_0RD1LC_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_071_07 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LB0LE_1RF0LG_1RG1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_071_08 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LF0LE_1LA0LF_0RG1LE_---1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_071_09 : ~halts (TM_from_str "1RB1LD_1RC1LB_1RD0RC_0LE0LG_1LA1LF_0LE0LF_---0RB") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=00 d1=01 *)
Lemma bec7_071_10 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LC1RD_1LA0RE_0RG1RF_---0RC_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_0RC1LD_1RA0LE_0LG1LF_---0LC_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C [0;0] [0;0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_071_11 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_1RC0LD_1RG0RF_1LA0LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_1LC0RD_1LG0LF_1RA0RA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_071_12 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0LF_0LE1LA_1RC1LE_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_071_13 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LB_1LE0RD_0LA1RF_0LB1LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_071_14 : ~halts (TM_from_str "1RB1LE_0RC1LA_1RD1LF_0LB0RD_0RF0LD_1LC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_071_15 : ~halts (TM_from_str "1RB1LE_1LC1RA_0RA0LD_1LB0LD_1RF0RF_---0RG_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_0LA0RD_1RB0RD_1LF0LF_---0LG_0RC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_071_16 : ~halts (TM_from_str "1RB1LE_1LC1RA_0RD0LC_1LB1RE_---1RF_0RG1LG_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_0LD0RC_1RB1LE_---1LF_0LG1RG_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_071_17 : ~halts (TM_from_str "1RB1LE_1LC1RA_1RF0LD_1LE0LC_1LC0RF_---0RG_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_1LF0RD_1RE0RC_1RC0LF_---0LG_1LB1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_071_18 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LD0LC_0RA0LC_1RA0RF_1RE1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RD0RC_0LA0RC_1LA0LF_1LE1LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_071_19 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0RD_1LE1RC_1LA0LE_0RG0RC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0LD_1RE1LC_1RA0RE_0LG0LC_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_071_20 : ~halts (TM_from_str "1RB1LE_1RC1RD_1RD0RC_0LA1LD_1LF1LD_0LG---_0LE1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_071_21 : ~halts (TM_from_str "1RB1LE_1RC1RE_1RD0RC_0LA1LD_1LF1RD_0LG---_0LE1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_071_22 : ~halts (TM_from_str "1RB1LF_0LC---_0LE1LD_1LB1LE_1RA0LC_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_071_23 : ~halts (TM_from_str "1RB1LF_1LC---_1RD0LC_0RD1RE_1LA1LC_0LG1LC_0RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_071_24 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RD1LC_1LA0RD_0LA1LG_0LA0LE_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
