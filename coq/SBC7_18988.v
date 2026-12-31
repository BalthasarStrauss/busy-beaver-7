(* SBC7_18988.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18988) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18988_00 : ~halts (TM_from_str "1RB0RE_0LC0LC_0LD1LC_1RE1RA_1RF0RG_1LC1RA_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18988_01 : ~halts (TM_from_str "1RB0RE_0LC0LC_1LF1RD_1RE1LF_0RC1LG_0LD0RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18988_02 : ~halts (TM_from_str "1RB0RE_0LC0LC_1RA1LD_1RE0LG_0RG0RF_0RC---_1LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C A [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18988_03 : ~halts (TM_from_str "1RB0RE_0LC0LC_1RA1LD_1RE0LG_1RB0RF_0RC---_1LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C A [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18988_04 : ~halts (TM_from_str "1RB0RE_0LC0LC_1RE1LD_0LB1RE_0RF1RG_1LC---_0RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F G [0] [0] [0;1;0] [0] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18988_05 : ~halts (TM_from_str "1RB0RE_0LC0LC_1RE1LD_0LB1RE_1RF1RG_1LD---_0RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F G [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18988_06 : ~halts (TM_from_str "1RB0RE_0LC0LC_1RE1LD_0LC1RB_0RF1LG_1LB1RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18988_07 : ~halts (TM_from_str "1RB0RE_0LC0LC_1RE1LD_0LC1RB_0RF1LG_1LD1RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18988_08 : ~halts (TM_from_str "1RB0RE_0LC0LC_1RF1LD_1RA0LG_0RC---_1RB0RA_1LF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C F [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18988_09 : ~halts (TM_from_str "1RB0RE_0LC0LD_1LD0RD_1LA1RE_0RC0LF_1LC1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RD_1RD0LD_1RA1LE_0LC0RF_1RC1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18988_10 : ~halts (TM_from_str "1RB0RE_0LC0LD_1LF1RD_1RE1LF_0RC1LG_0LD1RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18988_11 : ~halts (TM_from_str "1RB0RE_0LC0LE_1LE1LD_0RA---_0LF1RG_1RG1LC_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RE_1RE1RD_0LA---_0RF1LG_1LG1RC_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18988_12 : ~halts (TM_from_str "1RB0RE_0LC0LE_1LF1RD_1RE1RG_0RC1LF_0LD0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18988_13 : ~halts (TM_from_str "1RB0RE_0LC0LE_1RE1RD_0LB---_0RF1LG_1LB1RC_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18988_14 : ~halts (TM_from_str "1RB0RE_0LC0LE_1RE1RD_0LB---_0RF1LG_1LG1RC_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
