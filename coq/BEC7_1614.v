(* BEC7_1614.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1614) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1614_00 : ~halts (TM_from_str "1RB1LE_1LC1LG_1LD0LB_1RA1LD_1RF0LE_0RF0RA_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1614_01 : ~halts (TM_from_str "1RB1LE_1LC1RA_0LE0LD_1LB0LC_0RF0RG_1RG1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_0RE0RD_1RB0RC_0LF0LG_1LG1LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=10 d1=01 *)
Lemma bec7_1614_02 : ~halts (TM_from_str "1RB1LE_1LC1RA_0RD0LC_1LE1RF_1LC0RB_---1RG_0RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_0LD0RC_1RE1LF_1RC0LB_---1LG_0LB0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1614_03 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD0RC_0LA1LE_1LF1LD_0LG0RG_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1614_04 : ~halts (TM_from_str "1RB1LE_1RC1LB_0LD0RC_0RA1LA_1RF0LG_1LA0LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1614_05 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RC_0RD0LA_1LF0LE_1LG0LA_1LB---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1614_06 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RC_0RF0LA_1LF0LE_1LG0LA_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1614_07 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RC_1LA0LE_0LD0RF_0RG1RG_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=00 d1=01 *)
Lemma bec7_1614_08 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RB_0LA0LE_0LD0RA_0RG0RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD0LB_0RA0RE_0RD0LA_0LG0LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E A [0;0] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1614_09 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RA1LD_0LE0LE_1LA1RF_1LA0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=01 *)
Lemma bec7_1614_10 : ~halts (TM_from_str "1RB1LF_0LC0RB_1RE0RD_1LB0LE_1RC1RA_1LA0LG_---1LA") c0.
Proof. solve_bec7_vm 1000%N 0%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_1614_11 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LD1RD_0RE0RB_1LE0LF_1LA1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat F D B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1614_12 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LE_1RC0LF_1RA1LC_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1614_13 : ~halts (TM_from_str "1RB1LF_0RC0RB_1RD1RB_1LE---_1LF1RE_0LG0LF_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LB_1LD1LB_1RE---_1RF1LE_0RG0RF_0LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1614_14 : ~halts (TM_from_str "1RB1LF_1LB1RC_1RD1LC_1RE0RD_0LF0LG_0LA1LE_---1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1614_15 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD0LC_0RD0RE_1LA1RE_---0LG_0LA1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1614_16 : ~halts (TM_from_str "1RB1LF_1LC1RG_1LD0LC_0RE1RA_0RB1RD_1LC1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LG_1RD0RC_0LE1LA_0LB1LD_1RC1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1614_17 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD1LC_1RE0RD_0LA0LD_0LB0LE_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1614_18 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD0RB_1RE0LC_1RF---_1LA0LG_0LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1614_19 : ~halts (TM_from_str "1RB1LF_1RC0RC_0LD0RB_1RE1LC_1LF0LG_1LA0LE_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1614_20 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD0RB_1RA0LE_0LF1LD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1614_21 : ~halts (TM_from_str "1RB1LF_1RC1LB_1RD0RC_0LE1RC_1LA0LF_1RG0LE_1RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1614_22 : ~halts (TM_from_str "1RB1LF_1RC1RB_0RD0RA_1LE0RD_0LE0LF_0RG1LA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LB_0LD0LA_1RE0LD_0RE0RF_0LG1RA_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1614_23 : ~halts (TM_from_str "1RB1LG_0LC---_1LD1RC_0LG1LE_1RF1LE_1RD0RF_0LA0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1614_24 : ~halts (TM_from_str "1RB1LG_0LC---_1RD1LB_1RE0RD_0LA1LF_1RD1LF_0LB0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D [1] [0] [1] [1] 5000%N. Qed.
