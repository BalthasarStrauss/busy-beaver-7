(* SBC7_8528.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8528) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8528_00 : ~halts (TM_from_str "1RB1LE_0RC---_0RD1RG_1LE1RA_0LF1LB_0LA0RG_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8528_01 : ~halts (TM_from_str "1RB1LE_0RC---_0RD1RG_1LE1RA_0LF1LB_0LA0RG_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8528_02 : ~halts (TM_from_str "1RB1LE_0RC---_0RD1RG_1LE1RA_0LF1LG_0LA0RB_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_8528_03 : ~halts (TM_from_str "1RB1LE_0RC---_0RD1RG_1LE1RA_0LF1LG_0LA0RB_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8528_04 : ~halts (TM_from_str "1RB1LE_0RC---_0RD1RG_1LE1RA_0LF1LG_0LA0RG_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8528_05 : ~halts (TM_from_str "1RB1LE_0RC---_0RD1RG_1LE1RA_0LF1LG_0LA0RG_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8528_06 : ~halts (TM_from_str "1RB1LE_0RC---_0RD1RG_1LE1RA_0LF1RE_0LA0LA_0LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_8528_07 : ~halts (TM_from_str "1RB1LE_0RC---_0RD1RG_1LE1RA_0LF1RE_0LA0RE_0LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_8528_08 : ~halts (TM_from_str "1RB1LE_0RC---_0RD1RG_1LE1RA_0LF1RE_1RE0LA_0LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8528_09 : ~halts (TM_from_str "1RB1LE_0RC---_0RD1RG_1LE1RA_0LF1RF_0LA0LE_0LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_8528_10 : ~halts (TM_from_str "1RB1LE_0RC---_0RD1RG_1LE1RA_0LF1RF_0LA0RE_0LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8528_11 : ~halts (TM_from_str "1RB1LE_0RC---_0RD1RG_1LE1RA_0LF1RF_1RE0LA_0LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8528_12 : ~halts (TM_from_str "1RB1LE_0RC---_0RD1RG_1LE1RA_0LF1RG_0LA0RB_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_8528_13 : ~halts (TM_from_str "1RB1LE_0RC---_0RD1RG_1LE1RA_0LF1RG_0LA0RG_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_8528_14 : ~halts (TM_from_str "1RB1LE_0RC---_0RD1RG_1RE1RB_0LF0LB_0LA1LF_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_0LD1LG_1LE1LB_0RF0RB_0RA1RF_1RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
