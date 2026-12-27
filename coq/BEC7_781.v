(* BEC7_781.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 781) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_781_00 : ~halts (TM_from_str "1RB0LB_1RC1LB_0LD0RC_0RB1LE_0LF1LF_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_781_01 : ~halts (TM_from_str "1RB0LB_1RC1RA_1LD0RE_1RE0RD_1LF1RG_---1LG_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LA_1RD0LE_1LE0LD_1RF1LG_---1RG_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_781_02 : ~halts (TM_from_str "1RB0LC_0LC---_1LF0LD_1LE1LC_0LF0RE_1RG1LA_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=01 d1=11 *)
Lemma bec7_781_03 : ~halts (TM_from_str "1RB0LC_0RC0RG_1RD0RC_1LE1RB_---1LF_0LF0LA_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LG_1LD0LC_1RE1LB_---1RF_0RF0RA_0RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F A [0;1] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_781_04 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD1RF_0RE0LD_0LA1LC_0RG1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD1LF_0LE0RD_0RA1RC_0LG1LA_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_781_05 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD0RG_1LE1RD_0RF0LE_1LD1RB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LC_1LD0LG_1RE1LD_0LF0RE_1RD1LB_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_781_06 : ~halts (TM_from_str "1RB0LD_0LC0RE_0LF0RD_1LA0RD_0RB0LD_1LG---_1RD0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_781_07 : ~halts (TM_from_str "1RB0LD_0RC1RG_0RD1RF_1LE0RD_0LE1LF_1RC0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LG_0LD1LF_1RE0LD_0RE1RF_1LC0LA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_781_08 : ~halts (TM_from_str "1RB0LD_1LC---_1RD0LD_1RE0LG_1RF0RE_0LC1LF_0RA1LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat F E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_781_09 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LG1LD_1LA1LC_0RB1RF_---1RA_1RB0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_781_10 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LD1LC_0LE1LG_1RF1LE_0RA0RF_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_781_11 : ~halts (TM_from_str "1RB0LD_1LC1RA_0RD0LC_0LB1RE_0RF---_1RA1LG_1RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LA_0LD0RC_0RB1LE_0LF---_1LA1RG_1LG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_781_12 : ~halts (TM_from_str "1RB0LD_1LC1RA_1RD1LC_0LF1LE_---0LD_1RG0LF_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_781_13 : ~halts (TM_from_str "1RB0LD_1LC1RC_0LD1RA_0LA1LE_1LA0RF_1RE1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LC_0RD1LA_0RA1RE_1RA0LF_1LE1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_781_14 : ~halts (TM_from_str "1RB0LD_1RC1LF_0RD0RC_0LE0RB_1LA---_1LB0LG_1LF0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_781_15 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LC0LF_1LG1LE_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_781_16 : ~halts (TM_from_str "1RB0LE_0LC1LB_1RE1LD_0LB1LA_1RF0LG_1LB0RF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_781_17 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0LF_1LA1LE_1RC1LD_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_781_18 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD1RF_1LA0RG_0LB0RB_0RD---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RE_1RD1LF_1RA0LG_0RB0LB_0LD---_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E A [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_781_19 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RD_1LE1RF_1RB0LA_1RB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LD_1RE1LF_1LB0RA_1LB0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_781_20 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LG1LD_1RE1LB_1LA1LE_0RB1RA_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_781_21 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RD_1LA0RG_0LA0LF_1RA1RC_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LD_1RA0LG_0RA0RF_1LA1LC_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_781_22 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD0RC_0LA1LD_1LF0RE_0LB1LB_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_781_23 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0RG_1RF0LE_0LA1LC_---1RB_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD0LG_1LF0RE_0RA1RC_---1LB_1LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_781_24 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RF_1LA0RC_0LA1LD_0LG1RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LF_1RA0LC_0RA1RD_0RG1LA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
