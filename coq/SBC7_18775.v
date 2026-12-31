(* SBC7_18775.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18775) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18775_00 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LD1RG_0RE---_0RF1LF_0LA0RE_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18775_01 : ~halts (TM_from_str "1RB0LG_0RC1LE_0LD1RA_1RE0RB_1LF0RD_---0LA_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18775_02 : ~halts (TM_from_str "1RB0LG_0RC1LE_0LD1RA_1RE0RB_1LF0RD_---0LA_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18775_03 : ~halts (TM_from_str "1RB0LG_0RC1LE_0LD1RA_1RE0RB_1LF0RD_---0LA_1RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18775_04 : ~halts (TM_from_str "1RB0LG_0RC1LE_0RD0RB_1LE1RA_0LF---_0LA0LB_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1101 *)
Lemma sbc7_18775_05 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD0RE_0LE0LF_1RD1RC_1LA1RA_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18775_06 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD0RG_1RB1LF_---0LD_1LA1LB_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RE_1RD0LG_1LB1RF_---0RD_1RA1RB_0RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18775_07 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD0RB_1LE1RA_---0LF_0LA0LB_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18775_08 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD0RB_1LE1RA_---0LF_0LA0LB_1RG1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18775_09 : ~halts (TM_from_str "1RB0LG_0RC1LF_0LD1RA_1LE---_0LG0RB_0LA0RE_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18775_10 : ~halts (TM_from_str "1RB0LG_0RC1LF_0LD1RA_1LE---_1LF0RB_0LA0RE_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18775_11 : ~halts (TM_from_str "1RB0LG_0RC1LF_0LD1RG_1LE1LE_0LA0RB_0RD---_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18775_12 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD1RA_1LE---_0LG0RB_0LA0RE_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18775_13 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD1RE_0LE0RA_1RB1LD_---0RG_1LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18775_14 : ~halts (TM_from_str "1RB0LG_0RC1LG_0RD0RB_1LE1RA_0LF---_0LA1LB_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
