(* SBC7_14559.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14559) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14559_00 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RE_0LE---_1RB0LB_0RG0RA_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14559_01 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RE_0LE---_1RB1RF_0LG0RA_1LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14559_02 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RE_0LE1RG_1RB0LB_0LE0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14559_03 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RE_0LE1RG_1RB0LB_0RE0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14559_04 : ~halts (TM_from_str "1RB0RB_0RC1LG_0LD1RF_1RE0LD_1LE0LF_1RB1RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110001 d1=110101 d1a=- *)
Lemma sbc7_14559_05 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD0RA_0LE---_1LF0LD_1RA1LC_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1RG_1RD0LA_0RE---_1RF0RD_1LA1RC_1LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [1;1;0;0;0;1] [1;1;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14559_06 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RE_0LE---_0RF0LB_0LA1RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14559_07 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RE_0LE---_0RF0LB_0LA1RF_0RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14559_08 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RE_0LE0LB_0RF0LB_0LA1RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14559_09 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RE_0LE0LB_1RB1RF_0LD---_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14559_10 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RE_0LE1RF_1RB0RF_0LC0LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14559_11 : ~halts (TM_from_str "1RB0RB_0RC1LG_1RD0RE_0LE---_1RA0LF_1LG1RF_1RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14559_12 : ~halts (TM_from_str "1RB0RB_0RC1RA_0RD1RE_1LE1RF_0LF---_1RC0LG_0RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14559_13 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LB1RD_0LE---_1LG0LF_1LE1LE_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_14559_14 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LD1RE_0LE1LB_1RA0LF_1LG1LD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.
