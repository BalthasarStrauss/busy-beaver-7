(* BEC7_1724.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1724) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1724_00 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA0LE_0LG0RF_1RE0RC_---0LD") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1724_01 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA0RE_0LF0LG_1LE---_1LB1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1724_02 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_---0RF_0LD0RG_0LF0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1724_03 : ~halts (TM_from_str "1RB1LD_0RC1RB_0LD---_1LA0RE_1RF1RD_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_0RD---_1RA0LE_1LF1LD_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1724_04 : ~halts (TM_from_str "1RB1LD_1LC0RA_0RG1RA_0LF0LE_0LD1RB_0RC0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LA_0LG1LA_0RF0RE_0RD1LB_0LC0LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1724_05 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RC_1LE0LD_1RF0RA_0RC0RG_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_1RD1LC_1RE0RD_1LF0LA_0LC0LG_0RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1724_06 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RC_---1LE_0RB1LF_1LG0LB_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1724_07 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RG_---1LE_1LA0RC_1LB1LF_1RD1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G D [0] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1724_08 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RG_---1LE_1LA0RG_1LB1LF_0RE1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1724_09 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1LC0LA_1RC1RF_1LD0RG_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1724_10 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1LC0LA_1RC1RF_1RG0LC_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1724_11 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD0RE_1LA1LE_1LG0LF_1RB0LC_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1724_12 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LF1LG_1LG1LG_1LA0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1724_13 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0RA_1LB0LF_1LG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1724_14 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LA0LF_---1LE_0RE1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1724_15 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LF0LF_1LA1LE_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1724_16 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RB0LE_1LC0LF_---1LG_1RB0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1724_17 : ~halts (TM_from_str "1RB1LD_1RC1LB_0RD0RC_1LE1RD_1RA1LF_---0LG_0LB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1724_18 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RC_---0LE_1RA0LB_1RG0LB_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1724_19 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_1LE0RA_0RF1LG_---0LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1724_20 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_1RC0LD_0RG1RF_1RB0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_1LC0RD_0LG1LF_1LB0LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_1724_21 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RF_0LA---_1LA1LG_0RD0RC_1RC0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1724_22 : ~halts (TM_from_str "1RB1LE_1LC0LE_0LF1LD_0RA---_0LB0RF_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1724_23 : ~halts (TM_from_str "1RB1LE_1LC1RB_0LD0LC_0RE1RB_1RD1RF_0LF0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_0RD0RC_0LE1LB_1LD1LF_0RF0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1000 *)
Lemma bec7_1724_24 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1RB_0LF0LA_1LD0LG_1RE0RA_---0LE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [1;0;0;1] [1;0;0;0] [0;1;1;1] [1] 5000%N. Qed.
