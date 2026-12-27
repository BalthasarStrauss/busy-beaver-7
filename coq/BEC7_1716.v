(* BEC7_1716.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1716) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1716_00 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RE0LD_0LC1LG_0RB1RF_1RB1RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LE0RD_0RC1RG_0LB1LF_1LB1LE_1RC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1716_01 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LD1LC_1RA1LE_0LG1LF_1RC0LA_1RF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1716_02 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD1LC_1RE1LG_1LA1LE_0RB1RA_---1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1716_03 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LA1RD_1RC0RD_1LF0LA_---1LA_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1RA1LD_1LC0LD_1RF0RA_---1RA_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D E A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1716_04 : ~halts (TM_from_str "1RB0LE_1LC1LB_1RE0LD_0LB1LA_0LG1RF_1LC0RF_---0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1716_05 : ~halts (TM_from_str "1RB0LE_1LC1LB_1RE0LD_0LB1LA_0LG1RF_1LC0RF_---1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1716_06 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD0RC_0LA1LD_1RB1LB_1LA0LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1716_07 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD1RB_1LE0LD_1LF1LA_0RG1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD1LB_1RE0RD_1RF1RA_0LG1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1716_08 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_0LE0RD_1LF1LA_1RF1LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1716_09 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_1LE1LG_1RF1LA_---0LD_0LA0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1716_10 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD---_1LE1RA_0LA1LF_1LA0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD---_1RE1LA_0RA1RF_1RA0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1716_11 : ~halts (TM_from_str "1RB0LF_0LC0LF_0LD1LB_1LE1LB_0LF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1716_12 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LF0LD_1LE1LB_0RB1RG_1LA0RB_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1716_13 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RF1LD_1LE1LA_1RC---_1RG0LG_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1716_14 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RE_1LC---_1RC1RE_0LA1LG_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LE_1RC---_1LC1LE_0RA1RG_1RE0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1716_15 : ~halts (TM_from_str "1RB0LF_1LC0LC_1RD1LB_1RE0RD_1LA1RD_1LD0LG_---0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=01 d1=01 *)
Lemma bec7_1716_16 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RE0LD_1LB1RC_0RA0RF_1RG1RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LE0RD_1RB1LC_0LA0LF_1LG1LA_0RC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1716_17 : ~halts (TM_from_str "1RB0LF_1LC1RB_0RD0LC_1LE1RF_1RA0RG_0RE1LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LB_0LD0RC_1RE1LF_1LA0LG_0LE1RC_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1716_18 : ~halts (TM_from_str "1RB0LF_1LC1RB_1LD0LC_0RE0RA_0RF1RE_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LB_1RD0RC_0LE0LA_0LF1LE_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=01 d1=11 *)
Lemma bec7_1716_19 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LD0LC_1RB1RA_0RE1RB_---1LG_0RG0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C E B [0;1] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1716_20 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD0RG_1RE0RC_0LA1LB_1LB1LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1716_21 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD1LE_0LA1LC_1RB1LE_0RG---_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1716_22 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD0RA_1LE1RD_1LF0LE_1RC0LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD0LA_1RE1LD_1RF0RE_1LC0RE_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1716_23 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1LG0LA_1RC1LA_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1716_24 : ~halts (TM_from_str "1RB0LF_1RC1LF_0LD0RC_1RA0LE_---1LA_1LB0LG_1LB0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
