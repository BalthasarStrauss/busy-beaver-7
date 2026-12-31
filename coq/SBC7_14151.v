(* SBC7_14151.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14151) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14151_00 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RF_1RE1RA_1RB1LA_0RG1LD_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14151_01 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RG_0LE0RB_1RF0LF_0RC0LB_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14151_02 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RG_0RD1LE_0LA0RB_0RC0LB_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14151_03 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RG_0RD1LE_0LA0RB_0RC0LF_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14151_04 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RG_0RD1LE_0LA0RB_0RC1LD_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14151_05 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RG_0RD1LE_0LA0RB_0RC1RE_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14151_06 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RG_0RD1LE_0LA0RB_0RC1RE_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14151_07 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RG_0RD1LE_0LA0RF_0RC1RE_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14151_08 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RG_1LE0LE_0LG0RF_0RA0LD_1RF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14151_09 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RG_1LE0LE_0LG0RF_0RA0LD_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14151_10 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RG_1LE0RB_0RG1RA_0RC0LF_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14151_11 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RG_1LE1RG_0LA0RF_0RD0LF_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010 d1=011 d1a=- *)
Lemma sbc7_14151_12 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RA_1RE0LC_1RF0LG_1LE1RB_1LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D C [0] [1] [0] [1] [0;1;0] [0;1;1] [1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011100 d1=011101 d1a=01 *)
Lemma sbc7_14151_13 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RB_1LE1RA_0LG0RF_1LG1LE_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] [0;1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14151_14 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RF_0RE0LA_1LF0LA_0LG0RA_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LF_0LE0RA_1RF0RA_0RG0LA_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G A [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
