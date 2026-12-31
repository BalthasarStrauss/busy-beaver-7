(* SBC7_15147.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15147) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15147_00 : ~halts (TM_from_str "1RB0RG_0RC1LB_1RD1RA_1LE0RF_0LA0LB_0LE---_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15147_01 : ~halts (TM_from_str "1RB0RG_0RC1LB_1RD1RA_1LE0RF_0LA1RD_0LE---_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15147_02 : ~halts (TM_from_str "1RB0RG_0RC1LB_1RD1RA_1RE0LA_1LF---_0LA1RD_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_15147_03 : ~halts (TM_from_str "1RB0RG_0RC1LC_1LD1RA_0LE0RF_1LB1LF_0LC0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15147_04 : ~halts (TM_from_str "1RB0RG_0RC1LD_0LD---_1LE0RF_1RD0LB_1RA1RE_0RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15147_05 : ~halts (TM_from_str "1RB0RG_0RC1LD_0LD---_1LE0RF_1RD0LB_1RA1RE_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15147_06 : ~halts (TM_from_str "1RB0RG_0RC1LD_0LD---_1LE0RF_1RD0LB_1RA1RE_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15147_07 : ~halts (TM_from_str "1RB0RG_0RC1LD_0LD0RB_1RE0LA_0RF0LA_1LC1RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15147_08 : ~halts (TM_from_str "1RB0RG_0RC1LD_0LD1RA_0RE1RF_1LF---_0LA1LA_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15147_09 : ~halts (TM_from_str "1RB0RG_0RC1LD_0LD1RA_0RE1RF_1LF0RB_0LA1LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15147_10 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LA1RE_---0LE_0RF1LA_0LA0RB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15147_11 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LA1RE_---0LE_0RF1LA_0LA0RB_0LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15147_12 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LA1RE_---0LE_0RF1LA_0LA0RB_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15147_13 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LA1RE_---0LE_1RF0LF_0RC0RG_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15147_14 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD---_1LE0RF_1LG1LF_0RA0LG_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RD_1RD---_1RE0LF_1RG1RF_0LA0RG_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
