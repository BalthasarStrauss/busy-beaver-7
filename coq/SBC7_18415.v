(* SBC7_18415.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18415) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18415_00 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF0RG_1RG0LA_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=110010 d1a=11 *)
Lemma sbc7_18415_01 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF1LG_0LA0LA_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_18415_02 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF1LG_0LA0LA_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=110010 d1a=11 *)
Lemma sbc7_18415_03 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF1LG_1RE0LA_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_18415_04 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF1LG_1RE0LA_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_18415_05 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LF_1LE1RA_0RC0RB_0LG0RE_0LA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18415_06 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LF_1LE1RA_0RC0RB_0LG0RE_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_18415_07 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LF_1LE1RA_0RC0RB_0LG0RE_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18415_08 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LF_1LE1RA_0RC0RE_0LG0RE_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=110010 d1a=11 *)
Lemma sbc7_18415_09 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LF_1LE1RA_0RC0RE_0LG1LE_0LA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18415_10 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LG_1LE1RA_0LF0RB_0LA0LA_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18415_11 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LG_1LE1RA_0LF0RB_1RE0LA_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18415_12 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LG_1LE1RA_0LF0RB_1RG0LA_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18415_13 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LG_1LE1RA_0LF1LE_1RC0LA_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18415_14 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0LE_1RF0LC_0RF1RC_1RG0RF_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
