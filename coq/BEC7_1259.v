(* BEC7_1259.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1259) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1259_00 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RC1LD_1LA0LG_0RE0RA_0LC---_1LF0LD") c0.
Proof. solve_bec7_vm 1000%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1259_01 : ~halts (TM_from_str "1RB1LF_1RC---_0LC0LD_1RD1RE_1LC0RF_0RE1RG_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0RC0RD_1LD1LE_1RC0LF_0LE1LG_0LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1259_02 : ~halts (TM_from_str "1RB1LF_1RC---_1RD1LC_1RE0RD_1LA0LC_0LG1RG_0RE1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=001 *)
Lemma bec7_1259_03 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0LE_1LE---_0LF0RA_1LG0LC_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F B C [0] [1] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1259_04 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LC1RD_1LE0RC_0LA1LE_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1259_05 : ~halts (TM_from_str "1RB1LG_0LC---_1LF1LD_1RE0LD_0RE0RC_0LG1LA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1259_06 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RB_1RE1LD_1LD0RF_0LG1RC_0LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1259_07 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0LF_1LE1LF_0LG1RD_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1259_08 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0RA_1LE---_0LF0LC_1LG0LB_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1259_09 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RB_1LE0LB_0LF1LC_1LG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1259_10 : ~halts (TM_from_str "1RB1LG_1LC0LF_0LA0LD_1RE0LD_0RE0RF_1LB0LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1259_11 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LC_1RA0LE_1LF0RE_0LA---_1RB0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1259_12 : ~halts (TM_from_str "1RB1LG_1LC0RB_1RD1LC_0LE0RD_1LF---_0RB0LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1259_13 : ~halts (TM_from_str "1RB1LG_1LC1LB_1RD0LB_1LF0RE_0RD1RE_1LA---_0RE0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_1259_14 : ~halts (TM_from_str "1RB1LG_1RC---_0RD0RC_0LE1LD_0LF0LA_1RA1LE_1LC0RD") c0.
Proof. solve_becpos7_vm 1000%N 0%nat G C (@nil Sym) (@nil Sym) [0;1;1;1] [0;0;1;1] [1;0;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1259_15 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LD1RG_0RB1RE_1RB0LF_1LE1LF_---1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1259_16 : ~halts (TM_from_str "1RB1LG_1RC0RD_1RD---_1LE1RD_1RA1RF_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LD_1LD---_1RE1LD_1LA1LF_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1259_17 : ~halts (TM_from_str "1RB1LG_1RC1LB_1RD0RC_1LE0LF_1LA1LF_0LD0RB_1RB---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1259_18 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD0RB_0RF0LE_0LD1LC_1RC1RA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD0LB_0LF0RE_0RD1RC_1LC1LA_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1259_19 : ~halts (TM_from_str "1RB1RA_0LB0RC_1RD---_1LE1RD_0LF0LE_1RG1LF_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RB0LC_1LD---_1RE1LD_0RF0RE_1LG1RF_1RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1259_20 : ~halts (TM_from_str "1RB1RA_0LC0RB_0RA1LD_1RA1LE_1RG0LF_0LE---_1RB1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1259_21 : ~halts (TM_from_str "1RB1RA_0LC1RF_---1RD_1LE0LD_0RA1LD_0RG0RF_1RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1LF_---1LD_1RE0RD_0LA1RD_0LG0LF_1LE1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1259_22 : ~halts (TM_from_str "1RB1RA_0RC1LD_0RD---_1LE0RF_1LA0LG_1RD1RF_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1RD_0LD---_1RE0LF_1RA0RG_1LD1LF_0RE1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1259_23 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LE0LD_0LC1LB_0RF1RE_1RA0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RE0RD_0RC1RB_0LF1LE_1LA0LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1259_24 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB1RF_1RG1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB1LF_1LG1RD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
