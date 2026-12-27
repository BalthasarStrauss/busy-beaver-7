(* BEC7_1532.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1532) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1532_00 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RF1LD_0LE1LA_1LB---_1RG0LE_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1532_01 : ~halts (TM_from_str "1RB0LF_0LC1LF_0RD0RC_1LE0LG_1LA---_1RD1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1532_02 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RE_0RE0RG_1RC1LA_0LA1RC_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LE_0LE0LG_1LC1RA_0RA1LC_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1532_03 : ~halts (TM_from_str "1RB0LF_1LC0LC_1RD1LB_1RE0RD_1LA1RD_0LG0LB_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1532_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA1LD_1RE1LG_0RB1RE_1LA1LF_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1532_05 : ~halts (TM_from_str "1RB0LF_1LC1LD_1RD1LC_0LE0RD_1RC1LA_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1532_06 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LG0LF_1LA---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1532_07 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_1LE0RG_1RE0LA_1RD1LA_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1532_08 : ~halts (TM_from_str "1RB0LF_1RC1LG_0LD0RC_0LA0RE_1RD0RC_1RG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1532_09 : ~halts (TM_from_str "1RB0LG_0LC0LD_1LE1LD_1LB0RF_1LF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1532_10 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA1LD_0LE1LB_0RB0LF_1LG---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1532_11 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1RE1LA_1RF1RD_1LB0RF_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1532_12 : ~halts (TM_from_str "1RB0LG_0LC1LD_1LF1LD_1RE1LD_0RB0RE_0LA---_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1532_13 : ~halts (TM_from_str "1RB0LG_0LC1RG_1RE1RD_1RC---_1LF0RE_0LF0LA_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LG_1LE1LD_1LC---_1RF0LE_0RF0RA_0LC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1532_14 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RE0LD_0LC1RG_1LF0RD_1LC0RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LE0RD_0RC1LG_1RF0LD_1RC0LB_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1532_15 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RE1LD_0LB1LF_0RB1RA_1LC---_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1532_16 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RA_1RE0RB_1LF1RE_0LA0LF_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_0LD0LA_1LE0LB_1RF1LE_0RA0RF_1RF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=11 *)
Lemma bec7_1532_17 : ~halts (TM_from_str "1RB0LG_1RC0LF_1RD0RD_1RE0RC_0LF1LA_0LB1LF_---0RA") c0.
Proof. solve_bec7_vm 1000%N 0%nat F D C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1532_18 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RF1LE_0RG0LF_1RC0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1532_19 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RF_1LE0LG_1LF0LG_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1532_20 : ~halts (TM_from_str "1RB0RA_0LC0LE_0RE1LD_0LB---_1LF0RF_1LG0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1532_21 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LE1LD_0LC0LD_1LF---_1RG0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_1532_22 : ~halts (TM_from_str "1RB0RA_0LC0RA_0RG1LD_0LE---_1RF0LG_1RA1LF_1LE1LB") c0.
Proof. solve_bec7_vm 1000%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1532_23 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RE1LD_0RB1LF_1RA0LG_1LB0LE_1LB---") c0.
Proof. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1532_24 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE0RE_0LF1LA_0LG---_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
