(* BEC7_1912.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1912) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1912_00 : ~halts (TM_from_str "1RB1RA_1LC1LF_1RD1LB_0RE0RD_1LE0LB_---0LG_0LA0RA") c0.
Proof. solve_bec7_vm 1000%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1912_01 : ~halts (TM_from_str "1RB1RA_1LC1LG_---1LD_1LE0LD_1RF1LB_0RA1RE_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RG_---1RD_1RE0RD_1LF1RB_0LA1LE_0RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1912_02 : ~halts (TM_from_str "1RB1RA_1LC1LG_---1LD_1LE0LD_1RF1LB_0RA1RE_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RG_---1RD_1RE0RD_1LF1RB_0LA1LE_0LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1912_03 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RF_0LD1LE_1LG1RB_0RC1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RB_1RD0LF_0RD1RE_1RG1LB_0LC1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1912_04 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RB_0RF0LE_0LD1LC_---1LA_1RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD0LB_0LF0RE_0RD1RC_---1RA_1LC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1912_05 : ~halts (TM_from_str "1RB1RB_0RC0RD_0RD---_1LE1RC_1LF0LE_0RA1RG_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LD_0LD---_1RE1LC_1RF0RE_0LA1LG_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1912_06 : ~halts (TM_from_str "1RB1RC_0LA0RE_1LD0RG_0LD1LE_0RF1LB_---1RA_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LE_1RD0LG_0RD1RE_0LF1RB_---1LA_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1912_07 : ~halts (TM_from_str "1RB1RC_0RC1RB_1LD0RB_0LD1LE_1RF0LA_0RG1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LB_1RD0LB_0RD1RE_1LF0RA_0LG1LE_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1912_08 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF1RG_---1RG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF1LG_---1LG_0RA1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1912_09 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1LE_---1RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1RE_---1LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1912_10 : ~halts (TM_from_str "1RB1RC_1LC---_0LD1RD_1RA0LE_0LA1LF_1LD0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_0RD1LD_1LA0RE_0RA1RF_1RD0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1912_11 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RF1LD_1RA0LE_1LD0LD_0RC1RG_---1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1912_12 : ~halts (TM_from_str "1RB1RC_1LC1LG_0RA0RD_1LF1RE_1LA---_0LF0LB_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RG_0LA0LD_1RF1LE_1RA---_0RF0RB_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1912_13 : ~halts (TM_from_str "1RB1RC_1LC1RB_0RD0LC_1LB1LE_1RF0RE_1RA0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LB_0LD0RC_1RB1RE_1LF0LE_1LA0LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1912_14 : ~halts (TM_from_str "1RB1RC_1RC---_1RD0RA_1LE1RG_1LF1RE_0RD0LF_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC---_1LD0LA_1RE1LG_1RF1LE_0LD0RF_0RE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_1912_15 : ~halts (TM_from_str "1RB1RC_1RC0LG_0RD0RF_0LE0RC_1LF---_0RA1LG_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0RG_0LD0LF_0RE0LC_1RF---_0LA1RG_0RE0RG")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A G (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1912_16 : ~halts (TM_from_str "1RB1RC_1RC1LB_0LD0RC_1RB1LE_1LA0LF_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1912_17 : ~halts (TM_from_str "1RB1RC_1RC1RE_0RD0RG_1LA1RD_1LF---_0LF0LB_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LE_0LD0LG_1RA1LD_1RF---_0RF0RB_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1912_18 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1LC_1RE0RG_0RF---_1LB0RF_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1RC_1LE0LG_0LF---_1RB0LF_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1912_19 : ~halts (TM_from_str "1RB1RD_0LC---_1RD1LC_1RA0LE_0LF1LD_1RG0LE_0RG1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1912_20 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0RD_1LE0RA_1LF1RE_0RG0LF_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_0LD0LD_1RE0LA_1RF1LE_0LG0RF_1RE1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1912_21 : ~halts (TM_from_str "1RB1RD_1LC1RA_0RC1RA_1LE---_0LG0LF_1LF1LE_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1912_22 : ~halts (TM_from_str "1RB1RD_1LC1RB_0LD0LC_1RE1LE_0RA0RF_1RG0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0RD0RC_1LE1RE_0LA0LF_1LG0RB_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1912_23 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0LB_1LE0RA_1LF1RE_0RG0LF_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_0LD0RB_1RE0LA_1RF1LE_0LG0RF_0RC0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1912_24 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LA1LE_1LD0LF_---1LG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
