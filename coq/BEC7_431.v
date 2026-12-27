(* BEC7_431.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 431) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_431_00 : ~halts (TM_from_str "1RB0LC_1LA1RB_1RD0RE_1RC0RB_1RF---_1LG1RE_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LB_1LD0LE_1LC0LB_1LF---_1RG1LE_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_431_01 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RD---_1LE0RC_1LF1RE_0RG0LF_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_0LD---_1RE0LC_1RF1LE_0LG0RF_0RE1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_431_02 : ~halts (TM_from_str "1RB0LC_1LC1RD_0RE0RB_0RB1RG_1LF1RE_0LA0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_0LE0LB_0LB1LG_1RF1LE_0RA0RF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_431_03 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LG0LD_1LA1LD_1RF0RF_1LA0RE_---0RC") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_431_04 : ~halts (TM_from_str "1RB0LD_0RC1RA_1LD1RD_1LE1RF_1RB0LE_1RB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LA_1RD1LD_1RE1LF_1LB0RE_1LB0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_431_05 : ~halts (TM_from_str "1RB0LD_0RC1RG_0RD1RF_1LE0RD_0LE1LF_1RC0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LG_0LD1LF_1RE0LD_0RE1RF_1LC0LA_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_431_06 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RB1RA_1LA0RE_0LF1LG_1LD1LC_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_431_07 : ~halts (TM_from_str "1RB0LD_1LC0RG_0RD1RC_1LE1RA_1LF0RD_1RC0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_0LD1LC_1RE1LA_1RF0LD_1LC0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_431_08 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LD1LC_0LE1LG_1RF0LE_0RF1LA_---0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_431_09 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LD0LC_1RE1LA_0RA1LA_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_1RD0RC_1LE1RA_0LA1RA_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_431_10 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RE_0LA1LD_1LG0RF_1LA0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RD1LE_0RA1RD_1RG0LF_1RA0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_431_11 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RG_1LF1RE_1RD0RE_0LG0LF_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RD1LG_1RF1LE_1LD0LE_0RG0RF_0LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F G [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_431_12 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RG_1LE0RB_1LA---_1LB0LF_0RC0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_431_13 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RB_0LG1LC_0LA1LF_1RF1RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LB_0RG1RC_0RA1RF_1LF1LA_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=0 d1=01 *)
Lemma bec7_431_14 : ~halts (TM_from_str "1RB0LD_1RC1RD_0LA0RF_1LG1LE_1LB0LE_0RC1LC_0RE---") c0.
Proof. solve_bec7_vm 1000%N 0%nat E F C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_431_15 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1RC0LF_1RB1RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1LC0RF_1LB1LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_431_16 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LA1LC_1RC1RF_1LE0RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_0RA1RC_1LC1LF_1RE0LG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_431_17 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA1LD_1LE1LB_1LA0LG_0RB0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_431_18 : ~halts (TM_from_str "1RB0LE_0LC1LB_1RE1LD_0RE1LA_1RG0LF_1LB---_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_431_19 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RG1LD_0RE1LA_---0LF_1LB0RF_1RF1LB") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_431_20 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LB_0RB0LG_1RF1LE_0LD0RF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_431_21 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1LF_1LA1LE_1RC1LD_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_431_22 : ~halts (TM_from_str "1RB0LE_0RC0LC_1RD1LG_0LA0RD_1LF1LB_1RA0LB_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_431_23 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0RC_1LA1RF_1LD0LA_1RD1LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0LC_1RA1LF_1RD0RA_1LD1RC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_431_24 : ~halts (TM_from_str "1RB0LE_0RC1LA_0LD0RF_1LB0LD_0RC---_1LD1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RA_0RD0LF_1RB0RD_0LC---_1RD1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D [1] [0] [0;1] [1;1] 5000%N. Qed.
