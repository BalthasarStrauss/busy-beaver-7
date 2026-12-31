(* SBC7_19517.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19517) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=101 d1a=1 *)
Lemma sbc7_19517_00 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RG_0RD1LA_1RA0RF_---0RB_0LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [1] [1] [1] [0;0;1] [1;0;1] [1;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=101 d1a=1 *)
Lemma sbc7_19517_01 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RG_1RB1LA_1RA0RF_---0RB_0LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [1] [1] [1] [0;0;1] [1;0;1] [1;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_19517_02 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD1RF_0RB1LA_1RA0RF_---0LG_0RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [1] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_19517_03 : ~halts (TM_from_str "1RB1LC_1LA1RF_0LD0LG_0RE1LB_1RB1RD_1LE0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_0RD0RG_0LE1RB_1LB1LD_1RE0RA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19517_04 : ~halts (TM_from_str "1RB1LC_1LA1RF_0LD0RA_1LE1LG_1RC1LC_0RC1RE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_19517_05 : ~halts (TM_from_str "1RB1LC_1LA1RF_0RD0LA_0RG1LE_1LA0RG_---0RE_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_0LD0RA_0LG1RE_1RA0LG_---0LE_1LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [0;1;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_19517_06 : ~halts (TM_from_str "1RB1LC_1LA1RF_0RD0LA_1RD1LE_1LA0RG_---0RE_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_0LD0RA_1LD1RE_1RA0LG_---0LE_1LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [0;1;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19517_07 : ~halts (TM_from_str "1RB1LC_1LA1RF_0RD0RF_1RB0LE_1LD1RE_1RC1RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_19517_08 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD1LE_---0LE_1RG1LA_0RA0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G F [1] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=101 d1a=1 *)
Lemma sbc7_19517_09 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0RE_1RE1LA_---0LF_0LD0RB_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [1] [1] [1] [0;0;1] [1;0;1] [1;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19517_10 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD1LA_1RF0LE_---0LC_1LA0RB_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [1] [1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19517_11 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD1LA_1RF0LE_---0LC_1RA0RB_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [1] [1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19517_12 : ~halts (TM_from_str "1RB1LC_1LB0RA_0LD0RE_1RE0LA_0RF---_0LA1RG_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19517_13 : ~halts (TM_from_str "1RB1LC_1LB0RA_0LD0RE_1RE0LA_0RF---_0LA1RG_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19517_14 : ~halts (TM_from_str "1RB1LC_1LB0RA_0LD0RE_1RE0LA_0RF---_1LC1RG_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
