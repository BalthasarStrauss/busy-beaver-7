(* BEC7_982.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 982) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_982_00 : ~halts (TM_from_str "1RB0LE_0LB1LC_0LD1LD_1RA0LC_1RF0LE_0RF0RG_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_982_01 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LE0LD_1LB0RG_1LA1LE_0RB1RG_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_982_02 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1LA0RD_1LG1LF_1LC1LA_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_982_03 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0RC_1LA0LF_1LD---_0LE1RB_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_982_04 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_1LA0RA_1RB0LA_---1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LF_1RA0LA_1LB0RA_---1LG_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_982_05 : ~halts (TM_from_str "1RB0LE_1LC1LD_1LA1LB_0LG0RE_1LB1RF_1LA0RF_0LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_982_06 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LD1LC_0RA0RD_0LF1LA_1LG---_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_982_07 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LD0LC_1RA0RF_1RD1RF_0RE1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_1RD0RC_1LA0LF_1LD1LF_0LE1RG_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_982_08 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA1LB_---0RB_0LF1RE_1RG1LF_1LC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_982_09 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD---_1LE---_1LA1LF_1LA1LD_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_982_10 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1LC_0LB0RD_1LG0LF_0RB1LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_982_11 : ~halts (TM_from_str "1RB0LF_0LB0RC_0LD0RC_1RE1LA_1RC1LE_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_982_12 : ~halts (TM_from_str "1RB0LF_0LC0LF_0LD1LB_1LE1LC_1RC---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_982_13 : ~halts (TM_from_str "1RB0LF_0LC1LA_1RD1LC_1RE0RD_0LB0RD_1LC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_982_14 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RE1LD_1RE1LA_1RG1LF_---0LG_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_982_15 : ~halts (TM_from_str "1RB0LF_0LC1RE_---0LD_1LA1LD_1LA0RE_1RB1LG_1LD0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_982_16 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA1LD_0LE1RA_0RB---_1RG1LF_0LC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_982_17 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD1LE_1RE1LF_1LF---_1LA1LC_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_982_18 : ~halts (TM_from_str "1RB0LF_1LC0RA_0LF1RD_0RB1RE_1LF---_1LG1RF_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0RF1LD_0LB1LE_1RF---_1RG1LF_0LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_982_19 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RB1LA_1RE1RD_1LC0LB_0LG0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_0LB1RA_1LE1LD_1RC0RB_0RG0RA_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_982_20 : ~halts (TM_from_str "1RB0LF_1LC1LC_1RD1LB_0LF0RE_0RC0RD_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_982_21 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RD0RD_1LA1LD_1LA0RE_0LG0RF_1LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_982_22 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB0LE_1RF1LD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_982_23 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RC_0LD1LE_0LA0LA_0LG1LA_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_982_24 : ~halts (TM_from_str "1RB0LG_0LB0RC_1LD0RG_1RE0LD_0RF1RE_1LC0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RB0LC_1RD0LG_1LE0RD_0LF1LE_1RC0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
