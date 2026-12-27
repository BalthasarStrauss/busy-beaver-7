(* BEC7_026.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 26) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_026_00 : ~halts (TM_from_str "1RB1LA_1LC0LG_0LA0LD_1LE1RB_0RF---_0RB0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_026_01 : ~halts (TM_from_str "1RB1LA_1LC0LG_0LA1LD_1LE0RB_1LF---_0RB0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_026_02 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RD1RC_0RE---_0RF0RC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LE_1LD1LC_0LE---_0LF0LC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_026_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF0RE_0RA1LA_1LE0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_026_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RE_0LF1LC_0LE1LA_1RB1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_026_05 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA0LC_0RE1RD_1RF---_1LG0RF_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RA0RC_0LE1LD_1LF---_1RG0LF_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_026_06 : ~halts (TM_from_str "1RB1LB_0RC1LF_1LD0LE_0LC1LF_1LA---_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_026_07 : ~halts (TM_from_str "1RB1LC_0LC0RB_1RA1LD_0LE1LD_1RA0LF_---1LG_1RF1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_026_08 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA0RD_0RE1RC_0RF---_1LG0RF_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RA0LD_0LE1LC_0LF---_1RG0LF_0RG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_026_09 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LA0RD_1RF1RE_---0RD_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RA0LD_1LF1LE_---0LD_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_026_10 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD0RA_1LE1RD_0LF0LE_1RG1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD0LA_1RE1LD_0RF0RE_1LG1LD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=10 *)
Lemma bec7_026_11 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RG_0RE0LD_1LF0RE_0LA0RB_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1RD1LG_0LE0RD_1RF0LE_0RA0LB_1LC0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_026_12 : ~halts (TM_from_str "1RB1LD_1LC0LG_1RE1RA_---1LB_1LF0RE_1RF1RC_1LF0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_026_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD1RG_1LA1LE_1LC0LF_1LD---_0RC0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_026_14 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LA1RC_1LG1RB_1LB0LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_026_15 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD---_1RE1RD_1LA0LE_0RG0RA_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD---_1LE1LD_1RA0RE_0LG0LA_1RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_026_16 : ~halts (TM_from_str "1RB1LF_0LC1LE_1LD1LB_0RB0RD_0LF---_1RG0LA_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_026_17 : ~halts (TM_from_str "1RB1LF_1LB1LC_1LD0RG_0LE0LD_0LF---_1RG0LG_1LF0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat G A B [0] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_026_18 : ~halts (TM_from_str "1RB1LF_1LC---_0RC1RD_1LA1LE_1RC0LE_0LG1RG_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_026_19 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RB_0LG0LE_1LD0LF_1LA0LA_1LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_026_20 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0LF_0LE0LG_---0LF_1LA1LD_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0011 *)
Lemma bec7_026_21 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LE1LD_1LC---_1LA0RC_1RB0RF_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_026_22 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RE0LD_1LE---_0LF1LE_1RA1LA_1LE0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_026_23 : ~halts (TM_from_str "1RB1LG_1LC1LB_1RD0LB_1LF0RE_0RD1RE_1LA---_0RB0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_026_24 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RB_---1LE_1LF1LB_---1RA_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
