(* SBC7_13773.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13773) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13773_00 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RE_0RC0LE_0RF1RG_1LG1RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13773_01 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RF_0LC0LE_1LF1LC_0LG1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LF_0RC0RE_1RF1RC_0RG1LA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13773_02 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RF_0LC0LE_1LF1LC_1LG1RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LF_0RC0RE_1RF1RC_1RG1LA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13773_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RF_1LB0LE_1LF1LC_0LG1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LF_1RB0RE_1RF1RC_0RG1LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13773_04 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_0RC0LE_1RC0LG_0LE1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13773_05 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_0RC0LE_1RF0LB_0LB1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13773_06 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_0RC1LE_0LD1RA_0LB1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13773_07 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1LB_1RE0LE_1RC0LB_0RG1RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13773_08 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1LF_1RE0LE_1RC0LB_0RB0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_13773_09 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1LG_1LG1LE_1LC---_1RB1RG_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1RG_1RG1RE_1RC---_1LB1LG_0LD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A C [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_13773_10 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RE_0LE1RD_1LB0LC_1RB1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C B [0] [1] [1;0;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13773_11 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RE_0LG1LE_0RB0LD_1RC---_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13773_12 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RE_1LE1RC_0RF0LG_0RB0LC_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13773_13 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RE_1LE1RC_0RF1LG_0RB0LC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13773_14 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RG_0LE1RD_0RA1LA_0LA---_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
