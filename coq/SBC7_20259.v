(* SBC7_20259.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20259) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_20259_00 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1LE_1RF0LC_1LC0LF_1LG1LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD1RE_1LF0RC_1RC0RF_1RG1RA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E C [0] [1] [1;0;1] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_20259_01 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1LE_1RF0LC_1LC0LF_1LG1LA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD1RE_1LF0RC_1RC0RF_1RG1RA_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E C [0] [1] [1;0;1] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20259_02 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1RE_---0LC_0RF0RB_1LG0LF_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20259_03 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1RE_---0LC_1RF0RB_0LG0LD_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20259_04 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1RE_---0LC_1RF0RB_1LD0LG_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20259_05 : ~halts (TM_from_str "1RB1RE_1RC0RA_1RD1RF_1LE---_1LG0LF_1RA1LG_1LB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B A [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20259_06 : ~halts (TM_from_str "1RB1RE_1RC0RB_0RD1RC_1LE1LF_1LD---_0LB0LG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LB_0LD1LC_1RE1RF_1RD---_0RB0RG_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_20259_07 : ~halts (TM_from_str "1RB1RE_1RC0RB_1LD0RA_1RB0LA_0LF---_1LF0LG_1LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_20259_08 : ~halts (TM_from_str "1RB1RE_1RC0RB_1LD0RE_1LG0LE_1RB1LF_0RF0LC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_20259_09 : ~halts (TM_from_str "1RB1RE_1RC0RB_1LD1RD_1LA0LC_1RC0RF_0RE1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C E [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_20259_10 : ~halts (TM_from_str "1RB1RE_1RC0RB_1LD1RF_0RG1LE_1RG1LF_0RA0LC_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20259_11 : ~halts (TM_from_str "1RB1RE_1RC0RB_1LD1RF_1RB1LE_1RG1LF_0RA0LC_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_20259_12 : ~halts (TM_from_str "1RB1RE_1RC0RB_1RD0RD_1LA1LG_0RG1RF_0LD---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20259_13 : ~halts (TM_from_str "1RB1RE_1RC0RC_0RD1RE_0LE---_1RF0RB_0LG0LG_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20259_14 : ~halts (TM_from_str "1RB1RE_1RC0RC_1LD1RE_---1LE_1RF0RB_1LF0LG_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
