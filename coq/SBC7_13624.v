(* SBC7_13624.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13624) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13624_00 : ~halts (TM_from_str "1RB0LD_0LC0RG_1RD0LD_0RE1LF_1LB1RC_0RA0RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13624_01 : ~halts (TM_from_str "1RB0LD_0LC0RG_1RD1RC_1LE0RA_0RF0LE_0LD1LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13624_02 : ~halts (TM_from_str "1RB0LD_0LC0RG_1RD1RC_1LE0RA_1RF0LE_1LF0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13624_03 : ~halts (TM_from_str "1RB0LD_0LC0RG_1RE1RD_0RE0LC_1LF1RA_0LA0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13624_04 : ~halts (TM_from_str "1RB0LD_0LC0RG_1RE1RD_0RE0LC_1LF1RA_0RD0LA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13624_05 : ~halts (TM_from_str "1RB0LD_0LC0RG_1RE1RD_0RE0LC_1LF1RA_0RD0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13624_06 : ~halts (TM_from_str "1RB0LD_0LC0RG_1RF1RD_0RE0LC_0LC1RA_1LF0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13624_07 : ~halts (TM_from_str "1RB0LD_0LC0RG_1RG0LD_1LE1RF_0LF0RA_0RB1RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13624_08 : ~halts (TM_from_str "1RB0LD_0LC0RG_1RG1LD_1LE1RF_0LF0RA_0RB1RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13624_09 : ~halts (TM_from_str "1RB0LD_0LC1LA_0LA1RD_0RE1RF_1LC1RA_0RG---_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_13624_10 : ~halts (TM_from_str "1RB0LD_0LC1LA_0RF0RD_1LE0RG_0LB1RC_1RG0RE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13624_11 : ~halts (TM_from_str "1RB0LD_0LC1LA_1RF1LA_1LE0LG_1LB0RG_0RE---_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RA_1LF1RA_1RE0RG_1RB0LG_0LE---_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13624_12 : ~halts (TM_from_str "1RB0LD_0LC1LA_1RG1LA_1LE0LB_1LF0RF_0LC0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RA_1LG1RA_1RE0RB_1RF0LF_0RC0LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13624_13 : ~halts (TM_from_str "1RB0LD_0LC1LB_1RC1RD_1RE0RG_1RF0LB_0LE---_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13624_14 : ~halts (TM_from_str "1RB0LD_0LC1LC_---1RD_0RE0RG_1LF1RA_0LA1LC_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
