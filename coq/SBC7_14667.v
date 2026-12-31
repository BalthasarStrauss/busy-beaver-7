(* SBC7_14667.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14667) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14667_00 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RA0LD_0LE1RD_1RC0LC_1RG---_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14667_01 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RB0LD_1RE0LE_0RF0RG_0LA1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14667_02 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RB1LD_0LE0LE_1LA0LG_1RA0RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14667_03 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RB1LD_0LE0RC_1LA0LG_1RA0RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14667_04 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RE1LD_0LB1LG_---0LF_1RG0LD_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LF_0LE1RD_0RB1RG_---0RF_1LG0RD_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14667_05 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RF0LD_1LE---_1LA0RC_1LE1RG_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14667_06 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_0LE1RD_0RC0LB_1RG1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14667_07 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RB1LD_0LE---_1RA1LE_0RA1RG_1LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14667_08 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RB1LD_0LE---_1RA1LE_0RA1RG_1LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14667_09 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RE0LD_0LC1RB_1RA1RD_1LE0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14667_10 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RE0LD_1LC1RB_0RG1RA_1RA0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14667_11 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RE0LD_1LC1RB_1RG1RA_1RA0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=101 d1a=- *)
Lemma sbc7_14667_12 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RE1LD_0RE1LG_---1RF_1RA0LB_1LC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [1] [0] [1;1] [0] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14667_13 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RF1LD_0LE1LG_0LC0RA_1LE1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LF_1LF1RD_0RE1RG_0RC0LA_1RE1LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14667_14 : ~halts (TM_from_str "1RB0RC_1LC0RG_0LD1LD_1RA1LE_0LB0LF_1LF0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_0RD1RD_1LA1RE_0RB0RF_1RF0RD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
