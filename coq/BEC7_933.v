(* BEC7_933.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 933) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_933_00 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RD1LC_1RG1LE_---0LF_1LD0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_933_01 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RA0LC_1LA0LE_1RC1LF_1LD0LG_---0LF") c0.
Proof. solve_becpos7_vm 1000%N 0%nat F A (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_933_02 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG1LD_1LE1LC_0LF---_1LC0LF_1RB1LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_933_03 : ~halts (TM_from_str "1RB0RA_1RC0LF_0LD---_0RG1LE_1LG1LF_0LB0RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_933_04 : ~halts (TM_from_str "1RB0RA_1RC1LF_1LD0RA_0LF0LE_1LA1LC_1LB0RG_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_933_05 : ~halts (TM_from_str "1RB0RA_1RC1LF_1LD0RA_1RB0LE_---1LC_1LB1RG_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_933_06 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LD1LC_1RE0LF_1RB---_1LG0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_933_07 : ~halts (TM_from_str "1RB0RB_1RC1LB_1LD0RC_0RE1RC_0LG0LF_1LG---_1RA1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=0001 *)
Lemma bec7_933_08 : ~halts (TM_from_str "1RB0RB_1RC1LE_1RD0RA_1LE1RA_0LB0LF_---0LG_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RE_1LD0LA_1RE1LA_0RB0RF_---0RG_1RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A G G (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_933_09 : ~halts (TM_from_str "1RB0RB_1RC1RB_1LD0RC_0LD0LE_1RF1LE_---1RG_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LB_1RD0LC_0RD0RE_1LF1RE_---1LG_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_933_10 : ~halts (TM_from_str "1RB0RC_0LA0LG_1LD1RC_1LE1RF_1RA0LB_1RD0RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1RD1LC_1RE1LF_1LA0RB_1LD0LF_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_933_11 : ~halts (TM_from_str "1RB0RC_1LC---_1LE0RD_0LE1RC_1LF1RE_0RG0LF_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1RE0LD_0RE1LC_1RF1LE_0LG0RF_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_933_12 : ~halts (TM_from_str "1RB0RC_1LC0RB_0LF1LD_1LE1LC_1RC0LG_1RA1LA_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_933_13 : ~halts (TM_from_str "1RB0RC_1RC0LG_0RD0RD_1RE1RB_1LF1LA_---0LE_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_933_14 : ~halts (TM_from_str "1RB0RC_1RC1LF_1LD0RA_1RB0LE_---1LC_1LB1RG_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_933_15 : ~halts (TM_from_str "1RB0RD_0RC1RF_0RD---_1LE1RD_1LA0LE_0RG1LA_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LF_0LD---_1RE1LD_1RA0RE_0LG1RA_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_933_16 : ~halts (TM_from_str "1RB0RD_0RC1RG_1LD1RF_1LE0RE_0LF0LE_0RA1RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LG_1RD1LF_1RE0LE_0RF0RE_0LA1LA_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_933_17 : ~halts (TM_from_str "1RB0RD_0RC1RG_1LD1RF_1LE0RE_0LF0LE_0RA1RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LG_1RD1LF_1RE0LE_0RF0RE_0LA1LA_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_933_18 : ~halts (TM_from_str "1RB0RD_1LC---_0LE0RA_1LC1RA_0RF1LE_1RG0LC_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_0RE0LA_1RC1LA_0LF1RE_1LG0RC_1LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_933_19 : ~halts (TM_from_str "1RB0RD_1LC1RB_1LD0LC_0RE0LA_0RF1RD_1LA1RG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_1RD0RC_0LE0RA_0LF1LD_1RA1LG_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_933_20 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1RE_0LC1RA_1LF0RG_0LF0LA_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_1LD1LE_0RC1LA_1RF0LG_0RF0RA_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_933_21 : ~halts (TM_from_str "1RB0RD_1RC1LG_1LD---_0RE1RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RG_1RD---_0LE1LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_933_22 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD1RF_0RA1LE_0LD0LE_0RA0LC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LG_1RD1LF_0LA1RE_0RD0RE_0LA0RC_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_933_23 : ~halts (TM_from_str "1RB0RE_0RC---_1RD1LG_0RE0RA_1RF0RF_1LG1RE_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1LD1RG_0LE0LA_1LF0LF_1RG1LE_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_933_24 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1RG0RF_---1RE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1LG0LF_---1LE_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
