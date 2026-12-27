(* BEC7_2020.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2020) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2020_00 : ~halts (TM_from_str "1RB0LG_0LC1RD_1RD1LC_0LE0RD_0RC1LF_0LA1LC_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=00 d1=11 *)
Lemma bec7_2020_01 : ~halts (TM_from_str "1RB0LG_0LC1RG_1LD1LC_0LE---_0LF0LE_1LA1LF_0RA0RG") c0.
Proof. solve_bec7_vm 1000%N 0%nat F G B [0;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2020_02 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0RF_1RE1RD_1LF---_1RC1RF_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA0LF_1LE1LD_1RF---_1LC1LF_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2020_03 : ~halts (TM_from_str "1RB0LG_1LC0LD_0LF1LA_1RE1LD_0RB0RE_1RB1LF_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_2020_04 : ~halts (TM_from_str "1RB0LG_1LC0RA_0LF1RD_0RB1RE_1LF---_1LG1RF_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0RF1LD_0LB1LE_1RF---_1RG1LF_0LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2020_05 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LA1LD_1LE1LB_1LF---_0RB1RF_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2020_06 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RC_0RF1LE_1LF0LA_0LA1LF_0LB1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2020_07 : ~halts (TM_from_str "1RB0LG_1RC---_1RD1LC_0RE0RD_1LF0LC_1LA0LC_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2020_08 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RA1LE_1LA0LF_0LE0LB_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2020_09 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1LE0LG_1LF0LD_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_2020_10 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LA1LD_1LB0LG_---1RF_1RA1LG_1LF0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2020_11 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LE1LD_0LC0LD_1LF0RG_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2020_12 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LE1LD_0LC0LB_1RA1LG_---0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2020_13 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1RA1RE_1LF0LG_1RB1LE_0LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=11 *)
Lemma bec7_2020_14 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1RE1LF_1RA1LA_0LF0LG_0LE---") c0.
Proof. solve_bec7_vm 1000%N 2%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_2020_15 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_0LE0LG_1LF0LE_1RA1LE_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat E A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2020_16 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LF0LD_1RE1LG_1LE1LB_1LA---_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2020_17 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD---_1LE0LD_1LG1LF_0LD0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2020_18 : ~halts (TM_from_str "1RB0RA_0RC1LC_0LD0RG_1LE0LC_1LF1LC_1RA1LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_2020_19 : ~halts (TM_from_str "1RB0RA_1LC0LD_0RE1LD_0LB0RG_1RF1LE_1RA1LF_0RF---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2020_20 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_1RF1LG_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2020_21 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0LF_1RA1LE_0RF1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2020_22 : ~halts (TM_from_str "1RB0RA_1LC0LF_0RB1LD_0LE---_0RB1LG_1RA1LF_0LC1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2020_23 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LB0RD_1RA1LE_1LG0RC_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2020_24 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LB---_1RA1LE_0RG0RE_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
