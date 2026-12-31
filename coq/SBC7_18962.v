(* SBC7_18962.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18962) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18962_00 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RD1LB_0RB0RE_1RA1RF_---0RA_0LA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18962_01 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RC1RA_1RE0LE_1LF0LB_0LG0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [0] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18962_02 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD0LC_1RB0LE_0LF1LF_0RB1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RD0RC_1LB0RE_0RF1RF_0LB1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18962_03 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RE0LD_0RE0LG_0LB0RF_1RA1RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18962_04 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RG1RA_1RE0LE_1LF0LB_0LC0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [0] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18962_05 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RG1RA_1RE0LE_1LF0LB_1LC0LE_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B A [0] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_18962_06 : ~halts (TM_from_str "1RB0RD_1LC0RB_1RA1RD_0RA1RE_0LF0LD_1LC1LG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18962_07 : ~halts (TM_from_str "1RB0RD_1LC0RC_0LE0LD_0RE0LG_1RF1LB_0RB1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_0RE0RD_0LE0RG_1LF1RB_0LB1RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18962_08 : ~halts (TM_from_str "1RB0RD_1LC0RC_0LF0LD_0RE1LC_1RC1RG_1RD1LC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18962_09 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RF0LD_1LE1RA_0LC1LG_1RD1LA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18962_10 : ~halts (TM_from_str "1RB0RD_1LC0RD_1RD0LB_0LA1RE_1RF0RG_0RC0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18962_11 : ~halts (TM_from_str "1RB0RD_1LC0RD_1RD0LB_0LA1RE_1RF1RG_0RC0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_18962_12 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LD1RA_1LE1RG_0LF1LC_1RC1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A E [1] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_18962_13 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LD1RA_1LE1RG_0LF1LC_1RG1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A E [1] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18962_14 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LF1LD_0RB0RG_1RA0LB_1LA---_0LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
