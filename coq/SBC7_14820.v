(* SBC7_14820.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14820) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14820_00 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RC_1RA0LB_0LF---_0RG1LC_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14820_01 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RC_1RA0LB_0LF---_0RG1RB_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14820_02 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RC_1RA0LB_0LF---_0RG1RC_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14820_03 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RC_1RA0LB_0RA---_0RG0RE_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14820_04 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RC_1RA0LB_0RA---_1RG0RB_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14820_05 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RC_1RA0LB_0RA0LG_0RE0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14820_06 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RC_1RA0LB_0RA0RG_0RE1LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14820_07 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RC_1RA0LB_0RA1RG_0RE1RC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14820_08 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RC_1RA0LC_1LA---_0RD0RG_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=111111 d1a=- *)
Lemma sbc7_14820_09 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RD_1LA0LG_---0RF_1RC1RA_0LC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [1] [1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14820_10 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LE0RD_1LB1LB_0LF0RD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_14820_11 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LE1LD_0RA0LE_1RA0LC_1LC0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LF_1RE1RD_0LA0RE_1LA0RC_1RC0LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C E [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_14820_12 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LE1LD_0RE0LC_0LF1RC_0RA1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_14820_13 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LE1LD_1RA0LE_1RA0LC_1LC0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LF_1RE1RD_1LA0RE_1LA0RC_1RC0LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C E [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_14820_14 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LE1LD_1RA0LE_1RA0LC_1LC0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LF_1RE1RD_1LA0RE_1LA0RC_1RC0LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C E [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.
