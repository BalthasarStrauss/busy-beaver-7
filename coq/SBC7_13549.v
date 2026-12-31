(* SBC7_13549.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13549) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_13549_00 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF0LG_1RE0RB_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_13549_01 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF0RF_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_13549_02 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF0RG_0LA0RE_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13549_03 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF0RG_0LA0RE_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_13549_04 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF0RG_0LA0RG_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=011001 d1a=011 *)
Lemma sbc7_13549_05 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF1LF_0LA0RG_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=011001 d1a=011 *)
Lemma sbc7_13549_06 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF1LF_0LA0RG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=110010 d1a=11 *)
Lemma sbc7_13549_07 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF1LG_0LA0RE_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_13549_08 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF1LG_0LA0RE_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=011001 d1a=011 *)
Lemma sbc7_13549_09 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF1LG_0LA0RG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_13549_10 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LF_1LE1RA_0RC---_0LG0RG_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_13549_11 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LF_1LE1RA_0RC0RE_0LG0RE_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=011001 d1a=011 *)
Lemma sbc7_13549_12 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LF_1LE1RA_0RC0RE_0LG1LE_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=110010 d1a=11 *)
Lemma sbc7_13549_13 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LF_1LE1RA_0RC0RE_0LG1LE_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=011001 d1a=011 *)
Lemma sbc7_13549_14 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LF_1LE1RA_0RC0RG_0LG1LG_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1] [0;0;0;1] 15000%N. Qed.
