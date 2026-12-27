(* BEC7_1889.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1889) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1889_00 : ~halts (TM_from_str "1RB1LG_0LC1LB_1LD1LA_1RE0RB_0LA0RF_0RE1RF_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat C F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1889_01 : ~halts (TM_from_str "1RB1LG_0LC1LB_1LF0LD_0RE0RD_1LA1RE_1RD1LF_---0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1889_02 : ~halts (TM_from_str "1RB1LG_0LC1RD_0LC1LA_1RE0RE_0RF1RE_1LC0RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LD_0RC1RA_1LE0LE_0LF1LE_1RC0LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1889_03 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LE1LD_1LC0LA_0RB1RA_1RB0RF_---0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1889_04 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RG_1LE---_1RA0LF_1RA1LD_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1889_05 : ~halts (TM_from_str "1RB1LG_0RC0RG_0LD---_1LE0RD_0LE0LF_1RA1RD_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LG_0RD---_1RE0LD_0RE0RF_1LA1LD_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1889_06 : ~halts (TM_from_str "1RB1LG_1LB1LC_1RD0LC_0RD1RE_1LF0RE_0LB0LA_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1889_07 : ~halts (TM_from_str "1RB1LG_1LB1RC_0LG1LD_---1RE_1RF1LE_1RC0RF_0LA1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1889_08 : ~halts (TM_from_str "1RB1LG_1LC1LB_1RD0LC_0RD0RE_1LF1RE_1LA0LB_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1889_09 : ~halts (TM_from_str "1RB1LG_1LC1LF_1LE0LD_0RD0RB_1LA0LG_1RD0LF_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1889_10 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RD1LC_1RE0RD_0LB0RE_0LG---_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1889_11 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_1LB1RE_---1RF_0RB0RD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_1RB1LE_---1LF_0LB0LD_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1889_12 : ~halts (TM_from_str "1RB1LG_1RC0LE_1RD1LC_0LB0RD_1LF0RE_0LG---_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1889_13 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1LD_0LG1LE_1RF0LE_0RF0RB_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1889_14 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LF_---1LE_0LG1RC_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1889_15 : ~halts (TM_from_str "1RB1LG_1RC0RB_0RD1RB_0LE0LE_1LF0LE_1LA1LD_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=1 *)
Lemma bec7_1889_16 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD---_1LE0RD_0LE1RF_1LA0RB_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD---_1RE0LD_0RE1LF_1RA0LB_1RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1889_17 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD1RC_1LA0LD_0RF0LD_1RA0RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD1LC_1RA0RD_0LF0RD_1LA0LF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1889_18 : ~halts (TM_from_str "1RB1RA_1LC0LB_1LD1LB_1LE0LG_0RF---_1RA1RG_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RB_1RD1RB_1RE0RG_0LF---_1LA1LG_0LE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1889_19 : ~halts (TM_from_str "1RB1RA_1LC0LE_1RE0LD_0LC1LB_1RD1RF_0RA1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RE_1LE0RD_0RC1RB_1LD1LF_0LA1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1889_20 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LE0LD_0LC1LG_0RF---_1RF1LB_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RE0RD_0RC1RG_0LF---_1LF1RB_1RC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1889_21 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LE0LD_0LC1LB_0RF1RE_0RG1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RE0RD_0RC1RB_0LF1LE_0LG1LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1889_22 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RF0LD_0LE1LB_0RC0LD_1RA1RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LF0RD_0RE1RB_0LC0RD_1LA1LG_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1889_23 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_0LA0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_0RA0LG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1889_24 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_0RG1RC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_0LG1LC_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
