(* BEC7_2183.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2183) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2183_00 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RF_0LA1LG_1LD0LA_0RG0RF_0RB1LE") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D F [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2183_02 : ~halts (TM_from_str "1RB0LE_1RC0LF_0RD0RF_1RE---_0RF1LG_1LG1RA_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_0LD0LF_1LE---_0LF1RG_1RG1LA_1RA1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B G [1] [1] [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2183_03 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD0RA_1LB1LE_0RG0LF_1RE---_0RC0LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2183_04 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0RF_1LE1RA_1RC1LD_0RG1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_1LD0LF_1RE1LA_1LC1RD_0LG1LB_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2183_05 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0RF_1LA1RA_0RB1LD_0RG0RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD0LF_1RA1LA_0LB1RD_0LG0LB_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2183_06 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0RF_1LA1RA_1LF1LD_1RC0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD0LF_1RA1LA_1RF1RD_1LC0LG_1LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2183_07 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0RF_1LA1RA_1LF1LD_1RC1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD0LF_1RA1LA_1RF1RD_1LC1RG_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2183_11 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RF_1LE1RA_1RC1LD_1RE1RB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LF_1RE1LA_1LC1RD_1LE1LB_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=00011 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2183_13 : ~halts (TM_from_str "1RB0LE_1RC1LD_1RD1RG_1LA0RF_1RF0LE_0LB0RC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_1LD1LG_1RA0LF_1LF0RE_0RB0LC_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2183_14 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD0RC_0LA1LD_1LF0LF_1RB0RB_---0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2183_16 : ~halts (TM_from_str "1RB0LE_1RC1RD_0LB0RF_1LA0RD_1LB0LE_1RG---_0RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_0RB0LF_1RA0LD_1RB0RE_1LG---_0LG0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat D E [1] [0] [0;0] [1;0] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2183_17 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD---_1LA0RG_1LD0LE_0RC0RD_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD---_1RA0LG_1RD0RE_0LC0LD_0RB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)
Lemma bec7_2183_18 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1LC_1LA0LE_0LD1LE_1RG---_0RB0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E G [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2183_19 : ~halts (TM_from_str "1RB0LF_0LC0RB_1RA1LD_1LA1LE_0LF---_1RB1LG_1LF1RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2183_20 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RD0RD_1RE1RG_1LA0RB_1LE0LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1LD0LD_1LE1LG_1RA0LB_1RE0RA_1LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2183_22 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LD1LC_0LE1LA_1RA0RE_1RC0LG_0LF---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2183_24 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RF0LD_1LE0LC_1LB0RA_0RE---_1RA0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B G [1] [0] [1;1;0;0] [0;1;0;0] [1;0;0;1] [0;1] 15000%N. Qed.
