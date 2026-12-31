(* SBC7_15683.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15683) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15683_00 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0LE_0LA0RE_0RF0LC_1RG0LE_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15683_01 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0LE_0LA0RE_0RF0LC_1RG1LB_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15683_02 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0LE_0LA0RE_0RF0LC_1RG1RG_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_15683_03 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RE_0LA0LG_1RF0LC_1RC0RB_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_15683_04 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RE_0LA0LG_1RF0LC_1RC0RB_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [0] [0;1] [0] [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_15683_05 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RE_0LA0LG_1RF0LG_1RC0RB_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [0] [0;1] [0] [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_15683_06 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RF_1RE1LB_0LA1LE_0RG0RE_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1RD0LF_1LE1RB_0RA1RE_0LG0LE_0RE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_15683_07 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RF_1RE1LB_0LA1LE_0RG0RE_1LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1RD0LF_1LE1RB_0RA1RE_0LG0LE_1RC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15683_08 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1LE_0LA0RE_0RF0LC_1LB1RG_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15683_09 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1LE_0LA0RE_0RF0LC_1LE1RG_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15683_10 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1LE_0LA0RE_0RF0LC_1RA1RG_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15683_11 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1LE_0LA0RE_0RF0LC_1RA1RG_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15683_12 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1LE_0LA0RE_0RF0LC_1RG0LE_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15683_13 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1LE_0LA0RE_0RF0LC_1RG1RG_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15683_14 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1LE_0LA0RE_0RF0LF_0LB1RG_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
