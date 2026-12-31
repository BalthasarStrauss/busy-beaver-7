(* SBC7_20088.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20088) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20088_00 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RE1RD_0LB1RF_1LA---_0RA0RG_0LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20088_01 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RF0LD_0RE0LD_1LB0RF_0RA1LG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20088_02 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RF0LD_0RE0RG_1LB---_0RA1LD_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20088_03 : ~halts (TM_from_str "1RB1RC_0LC1LC_1RE1LD_0LC1RF_0RA0LG_0RE0LC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20088_04 : ~halts (TM_from_str "1RB1RC_0LC1LC_1RF0LD_0RE0LD_1LB0RF_0RA1LG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20088_05 : ~halts (TM_from_str "1RB1RC_0LC1LC_1RF0LD_0RE0RG_1LB---_0RA1LD_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20088_06 : ~halts (TM_from_str "1RB1RC_0LC1LD_1RE1RD_0LB0LG_0RF0LE_0RA0RE_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20088_07 : ~halts (TM_from_str "1RB1RC_0LC1LD_1RE1RD_0LB1RG_0RF---_0RA0RE_0LE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20088_08 : ~halts (TM_from_str "1RB1RC_0LC1LD_1RF0LD_0RE0LD_1LB0RF_0RA1LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20088_09 : ~halts (TM_from_str "1RB1RC_0LC1LD_1RF0LD_0RE0LD_1LB0RF_0RA1LG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=010110 d1a=11 *)
Lemma sbc7_20088_10 : ~halts (TM_from_str "1RB1RC_0LC1LF_1RE1LD_0LB0LF_1RF---_0RA1RG_0RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [1;0;0] [0] [0;1;1;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20088_11 : ~halts (TM_from_str "1RB1RC_0LC1LG_1LE0RD_1RC0RA_1LF1LC_1RC0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1RG_1RE0LD_1LC0LA_1RF1RC_1LC0RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_20088_12 : ~halts (TM_from_str "1RB1RC_0LC1RA_1RE0LD_0RB0RG_0LF---_0LG1LF_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1LA_1LE0RD_0LB0LG_0RF---_0RG1RF_1LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20088_13 : ~halts (TM_from_str "1RB1RC_0LC1RD_1RF0LD_0RE1LB_1LB---_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20088_14 : ~halts (TM_from_str "1RB1RC_0LC1RE_---0LD_1LA1LC_1RF0RE_1LC1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
