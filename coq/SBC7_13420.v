(* SBC7_13420.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13420) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_13420_00 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD1RG_1LB1LF_0LA0LD_---0RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_13420_01 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD1RG_1LB1LF_0LA0LD_---0RC_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_13420_02 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD1RG_1LB1LF_0LA0LD_---0RG_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_13420_03 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD1RG_1LB1LF_0LA0LF_1LB0RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13420_04 : ~halts (TM_from_str "1RB0LC_0RC0LE_1RD1RG_1LE0RA_1RG1LF_0LD0RC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1LD1LG_1RE0LA_1LG1RF_0RD0LC_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_13420_05 : ~halts (TM_from_str "1RB0LC_0RC0LF_0LD1RD_0RE0RA_1LF---_0LG1LC_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RF_0RD1LD_0LE0LA_1RF---_0RG1RC_1LB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13420_06 : ~halts (TM_from_str "1RB0LC_0RC0LF_0RD0LC_1LE1RF_1LA0RB_0RG0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C G [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13420_07 : ~halts (TM_from_str "1RB0LC_0RC0LF_0RD0RE_1LE1RF_0LF---_1RC1LG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E F [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13420_08 : ~halts (TM_from_str "1RB0LC_0RC0LF_0RD1LE_1LB1RF_1LA0RB_0RG0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D E [1] [0] [1;0;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13420_09 : ~halts (TM_from_str "1RB0LC_0RC0LF_0RD1LE_1LE1RF_1LA0RB_0RG0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D E [1] [0] [1;0;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_13420_10 : ~halts (TM_from_str "1RB0LC_0RC0LF_0RD1RE_1LB1RC_1LB0RG_0LG---_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13420_11 : ~halts (TM_from_str "1RB0LC_0RC0LF_0RD1RE_1RE0RC_1LB0RG_0LG---_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C G [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_13420_12 : ~halts (TM_from_str "1RB0LC_0RC0LF_0RD1RE_1RE1RC_1LB0RG_0LG---_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D F [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_13420_13 : ~halts (TM_from_str "1RB0LC_0RC0LF_0RD1RG_1LE1RA_1LA0RG_---0LA_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13420_14 : ~halts (TM_from_str "1RB0LC_0RC0LF_0RD1RG_1LE1RF_1LA0RB_0RG0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D E [1] [0] [1;0;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;0;1;0] 15000%N. Qed.
