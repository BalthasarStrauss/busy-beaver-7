(* SBC7_19857.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19857) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19857_00 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD1RA_0LE0LA_0RB1LF_0LA1RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19857_01 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD1RA_0LE0LE_0RB1LF_0LA1RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19857_02 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD1RA_0RE0LA_0RB1LF_0LA1RD_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19857_03 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD1RA_0RE0LA_0RB1LF_0LA1RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19857_04 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD1RA_0RE0LE_0RB1LF_0LA1RD_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19857_05 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD1RA_0RE0LE_0RB1LF_0LA1RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_19857_06 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD1RA_1LE1RA_0RC0LA_0LB0LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD1LA_1RE1LA_0LC0RA_0RB0RA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19857_07 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD1RA_1RD1LE_0RB0LA_0LA1RE_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19857_08 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD1RA_1RE0LA_0RB1LD_0LA1RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19857_09 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD1RB_0RE---_0RF1LE_0LB1LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD1LB_0LE---_0LF1RE_0RB1RG_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_19857_10 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD0RB_1LE1RA_0LA1RA_0LB0LE_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19857_11 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD0RB_1RE1RA_0LA0LB_1RB0LE_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19857_12 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD0RB_1RE1RF_0LA0LB_1RB0LE_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19857_13 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD1LE_0RE1RA_1LF0RF_0LC0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD1RE_0LE1LA_1RF0LF_0RC0RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19857_14 : ~halts (TM_from_str "1RB1LF_0RC0RA_0LD0LG_1LE0LB_1RA1LC_1RB0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LA_0RD0RG_1RE0RB_1LA1RC_1LB0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
