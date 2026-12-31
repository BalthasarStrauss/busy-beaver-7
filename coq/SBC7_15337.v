(* SBC7_15337.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15337) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15337_00 : ~halts (TM_from_str "1RB1LB_0LC1LE_1RE1LD_0LE1RA_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RE_1LE1RD_0RE1LA_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=110 d1a=- *)
Lemma sbc7_15337_01 : ~halts (TM_from_str "1RB1LB_0LC1LF_0RG1RD_0RE0RF_1RF0LF_1LA0RC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F D [1] [0] [1] [0] [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15337_02 : ~halts (TM_from_str "1RB1LB_0LC1LF_1LE0RD_1RE---_0LA1RF_0RG0RC_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15337_03 : ~halts (TM_from_str "1RB1LB_0LC1LF_1RF1LD_1LE0RB_0RA1RF_0RD0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RF_1LF1RD_1RE0LB_0LA1LF_0LD0RG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15337_04 : ~halts (TM_from_str "1RB1LB_0LC1LG_0LE0RD_1RE1RG_0RF1RG_1LA---_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15337_05 : ~halts (TM_from_str "1RB1LB_0LC1LG_0LE0RD_1RE1RG_1RF1RG_1LG---_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15337_06 : ~halts (TM_from_str "1RB1LB_0LC1LG_0LF0RD_1RE---_1LF0RA_1LA0LC_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RG_0RF0LD_1LE---_1RF0LA_1RA0RC_1RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15337_07 : ~halts (TM_from_str "1RB1LB_0LC1LG_1LE1RD_0RC0LG_0LF0LD_1RB1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RG_1RE1LD_0LC0RG_0RF0RD_1LB1RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15337_08 : ~halts (TM_from_str "1RB1LB_0LC1LG_1RG1LD_0LE0RB_1RF0LB_1LF0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RG_1LG1RD_0RE0LB_1LF0RB_1RF0LA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15337_09 : ~halts (TM_from_str "1RB1LB_0LC1LG_1RG1LD_0LE1RA_0RF0LB_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1RG_1LG1RD_0RE1LA_0LF0RB_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_15337_10 : ~halts (TM_from_str "1RB1LB_0LC1RC_1LF1LD_0LE---_1LA0LB_0RG0RG_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LC_1RF1RD_0RE---_1RA0RB_0LG0LG_1LE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15337_11 : ~halts (TM_from_str "1RB1LB_0LC1RD_0RF0RD_1RE1LE_1LC0RA_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LD_0LF0LD_1LE1RE_1RC0LA_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_15337_12 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RE1RG_1RC1RF_---1RG_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E C [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_15337_13 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RE1RG_1RF1RA_1LA---_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_15337_14 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA1LA_0RB1RE_0RG0RF_1LB---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D E [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.
