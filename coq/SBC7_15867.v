(* SBC7_15867.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15867) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_15867_00 : ~halts (TM_from_str "1RB1LE_0RC---_0RD1RB_1LE1RA_0LF0RG_0LA0RG_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_15867_01 : ~halts (TM_from_str "1RB1LE_0RC---_0RD1RB_1LE1RG_0LF0RG_0LA0RB_1RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15867_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LB1RD_0RE0LG_1LF0LB_0LA0RD_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RB1LD_0LE0RG_1RF0RB_0RA0LD_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15867_03 : ~halts (TM_from_str "1RB1LE_0RC---_1LB1RD_0RE0LG_1LF1LB_0LA0RD_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RB1LD_0LE0RG_1RF1RB_0RA0LD_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15867_04 : ~halts (TM_from_str "1RB1LE_0RC---_1LC1RD_0RE0LA_0LA0RF_0RG0LC_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_15867_05 : ~halts (TM_from_str "1RB1LE_0RC---_1LC1RD_0RG0LE_0LA1RF_0RA0LD_1RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B D [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_15867_06 : ~halts (TM_from_str "1RB1LE_0RC---_1LC1RD_1RF0RA_0LA0RF_0RG0LC_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_15867_07 : ~halts (TM_from_str "1RB1LE_0RC---_1LC1RD_1RF0RA_0LA0RF_0RG0LC_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15867_08 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0LE_0LA0RB_0RF0LE_1RG0LB_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15867_09 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0LE_0LA0RB_0RF0LE_1RG1LD_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15867_10 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0LE_0LA0RB_0RF1LB_1RG0LB_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15867_11 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0LE_0LA0RB_0RF1RG_1RG0LB_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15867_12 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0LE_0LA0RB_0RF1RG_1RG1LD_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15867_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0LG_0LA0RD_0LF0LB_0RC0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0RG_0RA0LD_0RF0RB_0LC0RD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15867_14 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0LG_0LA0RD_0LF0LG_0RC0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0RG_0RA0LD_0RF0RG_0LC0RD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
