(* SBC7_15179.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15179) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_15179_00 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RC1LD_0LE---_1RF0LB_0RA0LA_1RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [1] [0;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15179_01 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RD0LB_0RA0LE_0LF0LB_1RC1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_15179_02 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RD0LB_0RA0LE_0LF0LD_1RC1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_15179_03 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RD0LB_0RA0LE_0LF0LG_1RC1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_15179_04 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RD0LB_0RA0LE_0LF1RB_1RC1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15179_05 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RF1LD_0RE0LC_1RA0LB_1RD1LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15179_06 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RF1RD_0LE1LE_1RA0LC_0LB1LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15179_07 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RG0LD_0LE---_0LF0RD_1RC0LG_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G E [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15179_08 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RG0LD_0LE---_1RD0LF_1RC0LG_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G E [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15179_09 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RG0LD_0LE---_1RD0LF_1RC1LC_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G E [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15179_10 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RG0LD_0LE---_1RD0LF_1RC1LC_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G E [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15179_11 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RG0LD_1LA0LB_1RF1RA_0RB0RF_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15179_12 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LA0LD_0LC---_1LF0RF_1LA0RC_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RA0RD_0RC---_1RF0LF_1RA0LC_1RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15179_13 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LA0RD_0RE0LB_1LC1RF_0RC1RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15179_14 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LA0RD_0RE0LB_1LC1RF_0RC1RA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
