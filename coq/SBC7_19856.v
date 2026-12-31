(* SBC7_19856.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19856) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19856_00 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD1RA_0LE0RG_1RB1LD_---0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19856_01 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD1RA_1RE0LB_1LF---_0LA0RG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19856_02 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD1RA_1RE1LA_1LF---_0LA0RG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19856_03 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD0LA_1RE0LA_1LA---_1LG0RB_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_0LD0RA_1LE0RA_1RA---_1RG0LB_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B F [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19856_04 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD0RB_1RE1RA_0LA0LB_0LE1RF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=- *)
Lemma sbc7_19856_05 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD0RF_1RE---_0LA1RB_1LG0RE_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_0LD0LF_1LE---_0RA1LB_1RG0LE_1RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19856_06 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD1LC_1RE0LA_1LA---_1LG0RB_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_0LD1RC_1LE0RA_1RA---_1RG0LB_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B F [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_19856_07 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD0LE_1LE1RA_0RD0LA_0LB0LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD0RE_1RE1LA_0LD0RA_0RB0RA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19856_08 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD0RF_0RD1LE_0LA0RE_1LG0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD0LF_0LD1RE_0RA0LE_1RG0LE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19856_09 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD0RF_0RD1LE_0LA1RB_1LG0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD0LF_0LD1RE_0RA1LB_1RG0LE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_19856_10 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD1LE_1LE1RA_0RD0LA_0LB0LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD1RE_1RE1LA_0LD0RA_0RB0RA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_19856_11 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD1LE_1LE1RA_0RD0LA_0LB1RC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD1RE_1RE1LA_0LD0RA_0RB1LC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_19856_12 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD1LE_1LE1RA_0RD1RA_0LB0LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD1RE_1RE1LA_0LD1LA_0RB0RA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_19856_13 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD1LE_1LE1RA_0RE1RA_0LB0LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD1RE_1RE1LA_0LE1LA_0RB0RA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_19856_14 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD1RA_0LE---_1LB1LF_0LG0RB_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;0;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
