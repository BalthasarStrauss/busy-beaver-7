(* SBC7_19723.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19723) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19723_00 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RA_0LA1RG_0LA0RF_---0LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19723_01 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RA_0LA1RG_0LA0RF_---0LC_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19723_02 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RA_0LA1RG_0LA0RF_---0LC_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19723_03 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RA_0LA1RG_0LA0RF_---0LC_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19723_04 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RA_0LA1RG_0LA0RF_---0LC_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19723_05 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RA_0LA1RG_0LA0RF_---0LG_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19723_06 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RA_0LA1RG_0LA0RF_0RD0LC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19723_07 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RA_1LB1LG_---0LF_0LD0RF_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1LA_1RB1RG_---0RF_0RD0LF_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B F [0] [1] [1;1;0] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19723_08 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RA_1LB1LG_---0LF_0LD1LB_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1LA_1RB1RG_---0RF_0RD1RB_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B F [0] [1] [1;1;0] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19723_09 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RA_1LB1LG_---0LF_0LD1LB_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1LA_1RB1RG_---0RF_0RD1RB_1LA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D B [1] [0] [1;0;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19723_10 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RF_0LA0LB_0RC1RG_1RB0LD_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19723_11 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RF_0LA0LE_0RC1RG_1RB0LD_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19723_12 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RF_0LA1LD_0RC1RG_1RB0LD_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_19723_13 : ~halts (TM_from_str "1RB1LE_0RC0RE_1RD1RD_1LA0LF_1LD0RF_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LE_1LD1LD_1RA0RF_1RD0LF_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19723_14 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD---_1LA1RG_1RA0LD_1RD0RF_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.
