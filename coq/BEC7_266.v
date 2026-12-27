(* BEC7_266.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 266) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_266_00 : ~halts (TM_from_str "1RB---_0LC0LF_0LE1LD_0LC0LE_1RA1LC_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_266_01 : ~halts (TM_from_str "1RB---_0LC0RA_0RE1RD_1RC0LG_1LF1RE_0LD0LF_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LA_0LE1LD_1LC0RG_1RF1LE_0RD0RF_0LA1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_266_02 : ~halts (TM_from_str "1RB---_0LC0RC_1RD0RC_1LE0LF_0LG1LF_0LD0RA_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=4 qL=- d1=0011 *)
Lemma bec7_266_03 : ~halts (TM_from_str "1RB---_0LC0RF_1LE0LD_0RB0RD_0LF1LG_1RD1LB_1LA0LC") c0.
Proof. solve_becpos7_vm 1000%N 4%nat C F (@nil Sym) (@nil Sym) [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_266_04 : ~halts (TM_from_str "1RB---_0LC0RG_1RE1RD_1RC0LD_0LF0LG_1RA1LD_0RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1LE1LD_1LC0RD_0RF0RG_1LA1RD_0LF0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_266_05 : ~halts (TM_from_str "1RB---_0LC1LB_1RD0LD_1RE0LB_0RF0RE_1LG1LD_0LF0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_266_06 : ~halts (TM_from_str "1RB---_0LC1LG_1LD0LB_0RE1RD_0RA1RF_1RG1RF_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1RD0RB_0LE1LD_0LA1LF_1LG1LF_1RC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_266_07 : ~halts (TM_from_str "1RB---_0RC0RD_0RD0LE_1RE1RB_1LF1LG_0RB1RC_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_0LD0RE_1LE1LB_1RF1RG_0LB1LC_1RE1RA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat C E (@nil Sym) (@nil Sym) [1;1;0] [0;1;0] [0;1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_266_08 : ~halts (TM_from_str "1RB---_0RC1LC_1RD1LF_0LE0RG_1RB1LA_1LC0LF_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_266_09 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1LC_1LE0LF_0LC1RC_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_266_10 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LA_0LE1LD_1RF1LE_0RG0RF_1LB1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_266_11 : ~halts (TM_from_str "1RB---_1LC0LD_1LE1LA_0LB1LB_1RF1LE_0LG0RF_0RE1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_266_12 : ~halts (TM_from_str "1RB---_1LC0LE_1RD1LC_1RA0RE_0RF1RE_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1LD1RC_1LA0LE_0LF1LE_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_266_13 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_0LE0RA_0LF0RD_1RF0RG_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_0RE0LA_0RF0LD_1LF0LG_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_266_14 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_0LE1RG_1RF1LE_1RA0RG_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_0RE1LG_1LF1RE_1LA0LG_0LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_266_15 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_1RF1RF_1RA0RG_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_1LF1LF_1LA0LG_0RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_266_16 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_1RE0LD_0RF0LD_1RF0LG_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_1LE0RD_0LF0RD_1LF0RG_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_266_17 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LC_1RA0LE_0LG0LF_0RC0RA_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_266_18 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LC_1RA0LE_0LG0LF_1RA0RA_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_266_19 : ~halts (TM_from_str "1RB---_1LC0RE_0RG0LD_1RA1RB_0LF0LE_1RC1LE_1RA0RC") c0.
Proof. solve_bec7_vm 500%N 4%nat E G C [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=00 d1=01 *)
Lemma bec7_266_20 : ~halts (TM_from_str "1RB---_1LC0RF_0RE1LD_0RD0LE_1RA0RC_0LG0LF_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F E B [0;0] [1;1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_266_21 : ~halts (TM_from_str "1RB---_1LC0RG_0LF1LD_1RE1LA_1LF1LE_1RB0LE_0RB1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=11 *)
Lemma bec7_266_22 : ~halts (TM_from_str "1RB---_1LC1LB_1RE0LD_1LA0LG_0LB1RF_1RE0RF_1LD1RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_266_23 : ~halts (TM_from_str "1RB---_1LC1LE_0LG1LD_1LA0RF_1RF0LE_0RF0RB_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_266_24 : ~halts (TM_from_str "1RB---_1LC1LF_1LD1RC_0LE0LD_0RF0LG_1RG0RG_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RD1LC_0RE0RD_0LF0RG_1LG0LG_0LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
