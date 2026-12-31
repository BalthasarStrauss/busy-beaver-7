(* BEC7_2226.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2226) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2226_00 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1LA_0LC0LE_0LF1LF_0LA1LG_1RD1LF") c0.
Proof. solve_becpos7_vm 5000%N 2%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2226_02 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LG_1LE0RD_1RF0LE_1LG1RD_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RG_1RE0LD_1LF0RE_1RG1LD_1RA1RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2226_04 : ~halts (TM_from_str "1RB---_0RC0RC_1LD0LG_0RE1LF_1RC0LF_1RD0LF_0RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LC_1RD0RG_0LE1RF_1LC0RF_1LD0RF_0LG1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E F [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2226_05 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0RC_0LE1RE_1RA1LF_1LG1LD_0LD0LC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2226_06 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0RC_0LE1RE_1RA1LF_1LG1LD_0LD1LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2226_08 : ~halts (TM_from_str "1RB---_0RC0RD_0LD1LA_0LE0RA_1LF1LC_1LG1RG_1RB0RE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G D [1] [0] [1;1;0;0] [1;0;0;0] [1;0;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2226_09 : ~halts (TM_from_str "1RB---_0RC0RD_0LD1LA_0LE0RG_1LF1LC_1LG1RG_1RB0RE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G D [1] [0] [1;1;0;0] [1;0;0;0] [1;0;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2226_11 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0LA_1LE0RE_1LF0LE_0RG0LF_1LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RA0RA_1RE0LE_1RF0RE_0LG0RF_1RA1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2226_12 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0LA_1LE0RG_0RF0LE_0LB1LD_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RA0RA_1RE0LG_0LF0RE_0RB1RD_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C E [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2226_13 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0LA_1LE0RG_0RF0LE_1LA1LD_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RA0RA_1RE0LG_0LF0RE_1RA1RD_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C E [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2226_14 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0LA_1LE0RG_1LE0LF_0RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RA0RA_1RE0LG_1RE0RF_0LC0RF_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2226_15 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0LA_1LE0RG_1LF---_0RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RA0RA_1RE0LG_1RF---_0LC0RF_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2226_16 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0LA_1LE0RG_1LF0LB_0RE0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RA0RA_1RE0LG_1RF0RB_0LE0RF_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2226_18 : ~halts (TM_from_str "1RB---_0RC0RD_1LA1RE_1LE0RG_1LF0LG_0RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RA1LE_1RE0LG_1RF0RG_0LC0RF_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2226_19 : ~halts (TM_from_str "1RB---_0RC0RD_1LA1RG_1LE0RG_0RF0LE_1LA1LD_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RA1LG_1RE0LG_0LF0RE_1RA1RD_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C E [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2226_20 : ~halts (TM_from_str "1RB---_0RC0RD_1LA1RG_1LE0RG_1LF0LB_0RE0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RA1LG_1RE0LG_1RF0RB_0LE0RF_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2226_21 : ~halts (TM_from_str "1RB---_0RC0RD_1LA1RG_1LE0RG_1LF1RB_1RD0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RA1LG_1RE0LG_1RF1LB_1LD0RF_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2226_22 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0LF_1LE1RA_0LG0LF_0RB0LE_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RD0RF_1RE1LA_0RG0RF_0LB0RE_0LA0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B F [1] [0] [0;0;0] [1;1;0] [1;0;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
