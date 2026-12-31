(* SBC7_15864.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15864) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15864_00 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RG_0LF1LC_0LA0LA_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15864_01 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RG_0LF1LC_0LA1LD_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15864_02 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RG_0LF1LC_0LA1LE_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15864_03 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RG_0LF1LC_1RE0LA_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15864_04 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RG_0LF1RE_0LA0LA_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15864_05 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RG_0LF1RE_0LA0LA_1RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15864_06 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RG_0LF1RE_0LA0LA_1RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15864_07 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RG_0LF1RE_0LA0LG_0RF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15864_08 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RG_0LF1RE_0LA0LG_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15864_09 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RG_0LF1RE_0LA0LG_1RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15864_10 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RG_0LF1RF_0LA0LA_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15864_11 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RG_0LF1RF_0LA0LA_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15864_12 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RG_0LF1RF_0LA0LA_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15864_13 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RG_0LF1RF_0LA0LE_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15864_14 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RB_1LE1RG_0LF1RF_0LA0LE_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.
