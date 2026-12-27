(* BEC7_172.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 172) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_172_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC1RF_1LB1RD_1RG---_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC1LF_1RB1LD_1LG---_1RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_172_01 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LD1RB_0LG1LE_0LF---_1RA1LF_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_172_02 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE0LD_1RA1LD_0LG0LF_1LF0LD_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_172_03 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LD0LB_0RE---_1RF0LF_1LG1RA_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_172_04 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0LD_1LE0LF_1RA1LG_1RE1LB_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_172_05 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LE0LG_1LF1LC_0RB---_1RB1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_172_06 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG1LD_1LE0LF_0LF---_1LB0LF_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_172_07 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RG1LD_1LE0LF_1RC---_1LB0LF_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_172_08 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_0RE0LF_1RA0RE_1RB0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_0LE0RF_1LA0LE_1LB0RG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_172_09 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF1LD_0LE---_1LB0LG_1RA1LF_0RD0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_172_10 : ~halts (TM_from_str "1RB0RA_1RC---_1LD0RA_1RC1RE_1LC0LF_0LE0LG_1LE1RG") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E A (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_172_11 : ~halts (TM_from_str "1RB0RA_1RC0LD_1RD1LE_0LC0RA_1LC0LF_1LG0LD_0RC---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_172_12 : ~halts (TM_from_str "1RB0RA_1RC1LD_1RD0LG_0LE0RA_0LG0LF_---1LB_1LC0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_172_13 : ~halts (TM_from_str "1RB0RB_0LC0RG_---1RD_1LE1LA_1LF1RE_0RD0LF_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0LG_---1LD_1RE1RA_1RF1LE_0LD0RF_1RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_172_14 : ~halts (TM_from_str "1RB0RB_1LC0RA_0LB0LD_1RE---_1RF1RA_1RE0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_172_15 : ~halts (TM_from_str "1RB0RB_1LC0RA_1LF0LD_1LE0LB_1RA1LD_1LD0LG_0LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_172_16 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LD1RC_0RE0LD_1LC1RA_1RG1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LF_1RD1LC_0LE0RD_1RC1LA_1LG1LB_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_172_17 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1LA0LE_1RG1RF_1LE0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1RA0RE_1LG1LF_1RE0LE_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_172_18 : ~halts (TM_from_str "1RB0RB_1RC---_1RD1RA_1RE1RD_1LF0RA_0RD1LG_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_1LD1LA_1LE1LD_1RF0LA_0LD1RG_1RF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_172_19 : ~halts (TM_from_str "1RB0RC_0RC---_1LD1RA_1LE1RG_1LF1RE_0RD0LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_1RD1LA_1RE1LG_1RF1LE_0LD0RF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_172_20 : ~halts (TM_from_str "1RB0RC_1LC---_1LE0RD_1RG1RC_1LF1RE_0RG0LF_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1RE0LD_1LG1LC_1RF1LE_0LG0RF_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_172_21 : ~halts (TM_from_str "1RB0RC_1LC0RB_1LD1RC_0RA0LE_0LD1LF_1LE0LG_---1RD") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_172_22 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RD0LC_0LB0RE_1LF---_1RG1LG_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LD0RC_0RB0LE_1RF---_1LG1RG_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_172_23 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RD1RC_1LE1RD_0LF0LE_1RB1LG_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LD1LC_1RE1LD_0RF0RE_1LB1RG_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_172_24 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1RC_1LE0RC_0RG0LF_0LE1LD_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1LD1LC_1RE0LC_0LG0RF_0RE1RD_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F E [0] [0] [0;1] [0;1] 5000%N. Qed.
