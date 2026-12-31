(* SBC7_14352.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14352) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14352_00 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RB_0LE1RF_1LD0LA_1RB---_0LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14352_01 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RB_0LE1RF_1LD0LA_1RB---_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14352_02 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RB_0LE1RF_1LD0LA_1RB---_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14352_03 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RB_0LE1RF_1LD0LA_1RB---_1LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14352_04 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RB_0LE1RF_1LD0LA_1RB---_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14352_05 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RB_0LE1RF_1LD0LA_1RB0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14352_06 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RB_0LE1RF_1LD0LA_1RB0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14352_07 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RB_0LE1RF_1LD0LA_1RB1RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_14352_08 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD0RG_1LE0RB_0LA0LF_1LE---_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD0LG_1RE0LB_0RA0RF_1RE---_0RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B E [1] [0] [0;1;0] [0] [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_14352_09 : ~halts (TM_from_str "1RB0LG_0RC0RE_1RD---_1LE0RA_1RD0LF_0RD1LA_1RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E A [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_14352_10 : ~halts (TM_from_str "1RB0LG_0RC0RE_1RD---_1LE0RA_1RD0LF_0RD1LA_1RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E A [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14352_11 : ~halts (TM_from_str "1RB0LG_0RC0RF_0LD1RA_0RE0RA_1LF---_0LA1RD_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14352_12 : ~halts (TM_from_str "1RB0LG_0RC0RF_0LD1RA_0RE0RA_1LF---_0LA1RD_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14352_13 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD0LA_1LD1RE_---1LF_1RB0LA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_0LD0RA_1RD1LE_---1RF_1LB0RA_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_14352_14 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD0LB_1LE1RA_1LF---_0LA0RF_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F A [0] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.
