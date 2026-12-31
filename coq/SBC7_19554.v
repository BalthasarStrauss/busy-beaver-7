(* SBC7_19554.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19554) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19554_00 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RE_0LA0LD_1LF0LC_1RF0RG_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_19554_01 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RE_0LA0LG_1RF0LC_1RC0RB_1RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_19554_02 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RE_0LA0LG_1RF0LG_1RC0RB_1RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19554_03 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RF_1RE0LD_0LA0RF_1RG0LC_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19554_04 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RF_1RE0LD_0LA0RF_1RG0LD_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19554_05 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1LE_0LA0LB_0RF0RE_1RA1RG_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19554_06 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1LE_1RA0LA_1LF1RG_1RE0RC_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_19554_07 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RD_1RE0RG_0LA0LF_0LA1LF_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1RD1LD_1LE0LG_0RA0RF_0RA1RF_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19554_08 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0LB_0RF0LA_0RG0RF_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19554_09 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0LB_0RF0LD_0RG0RF_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19554_10 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0LD_0LF0LA_0RG1RF_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19554_11 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0LD_0LF1RG_0RG1RF_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19554_12 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0LD_0RF0LA_1LG0RB_0RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19554_13 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0LD_0RF0RF_1RG0RB_1LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19554_14 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0LD_0RF1RF_1RG0RB_1LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
