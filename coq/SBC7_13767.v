(* SBC7_13767.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13767) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=1 *)
Lemma sbc7_13767_00 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RA_0LF1LE_1LF1RG_1RF1RC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13767_01 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RA_0LG0LC_0LE0RF_0RB---_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=1 *)
Lemma sbc7_13767_02 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RA_1LA1LE_1LF1RG_1RF1RC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13767_03 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RA_1LB0LD_0RF0LB_1LB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13767_04 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RE_1LA0LD_1RF0RC_1RA1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13767_05 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RE_1LB0LD_1RF0LB_1RA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13767_06 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RF_0LF0LE_0RB0LC_1RG1LA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13767_07 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RF_0LF0LE_0RB0LG_1LA1LA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13767_08 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RF_0LF0RC_0RB0LC_1LA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13767_09 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_0LG0RC_0RB1RF_0LA---_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13767_10 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_0RC1LE_0LF0RC_1RC0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LG_0LC1RE_0RF0LC_1LC0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_13767_11 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_1LF0RA_0RF1RF_1LC0LD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LG_1RF0LA_0LF1LF_1RC0RD_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F D [1] [1] [0;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13767_12 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LB_0RC1LE_0LF0RC_1RC0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RB_0LC1RE_0RF0LC_1LC0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13767_13 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LB_1RB1LE_0LF0RC_1RC0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RB_1LB1RE_0RF0LC_1LC0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_13767_14 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LG_0LF0RA_0RB1LA_1LC---_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RG_0RF0LA_0LB1RA_1RC---_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A C [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.
