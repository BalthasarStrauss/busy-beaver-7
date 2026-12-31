(* SBC7_13687.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13687) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13687_00 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD0RB_0LE1RG_1LA1RE_0LA---_1LG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13687_01 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD0RB_0LE1RG_1LA1RE_0LG---_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13687_02 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD0RG_0RE0LG_1LF1RA_0LA---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13687_03 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD1RD_0RE0LG_1LF1RA_0LA---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13687_04 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD1RD_0RE0LG_1LF1RA_0LA---_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13687_05 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD1RD_0RE1LG_1LF1RA_0LA---_0LB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13687_06 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD1RG_0RE0LG_1LF1RA_0LA---_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13687_07 : ~halts (TM_from_str "1RB0LD_0RC1RG_0LD0RE_1RE0LE_0RF0LE_1LC1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13687_08 : ~halts (TM_from_str "1RB0LD_0RC1RG_0LD0RE_1RE1LG_0RF---_1LC1RB_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13687_09 : ~halts (TM_from_str "1RB0LD_0RC1RG_0LD1RA_0RE1LD_1LF1RF_0LA0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13687_10 : ~halts (TM_from_str "1RB0LD_0RC1RG_0LD1RA_0RE1LF_1LF0RA_0LA1RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13687_11 : ~halts (TM_from_str "1RB0LD_0RC1RG_0LD1RA_0RE1LF_1LF0RB_0LA0RE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_13687_12 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LB1RD_0RE0LG_1LF1RA_0LA---_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_13687_13 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LB1RD_0RE0LG_1LF1RA_0LA---_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13687_14 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LC0LA_1RE1RC_1LF0RA_0LG0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LG_1RC0RA_1LE1LC_1RF0LA_0RG0RE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.
