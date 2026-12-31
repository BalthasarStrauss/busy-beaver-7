(* SBC7_14520.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14520) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14520_00 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RE1LD_0LB0LB_---1LF_1RA1RC_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14520_01 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RE1LD_0LB0RC_---1LF_1RA0RC_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14520_02 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RE1LD_0LB0RC_---1LF_1RA0RC_0RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14520_03 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RE1LD_0LB1LG_---1LF_1RA0RC_0RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14520_04 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RE1LD_1RC0LB_---1LF_1RA0RC_0RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14520_05 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RE1LD_1RC0LB_1RB1LF_1RA---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14520_06 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RE1LD_1RE0LB_---1LF_1RA1RC_0RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14520_07 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LD0LD_1LE---_1LF1RF_0LG0LC_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_1RD0RD_1RE---_1RF1LF_0RG0RC_1RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14520_08 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF0LD_0RE---_0LC0RE_1RA1LE_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_1RF0RD_0LE---_0RC0LE_1LA1RE_0RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C F [1] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1000 d1a=- *)
Lemma sbc7_14520_09 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA0LD_1LE---_0LF1RG_1LB0RG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G A [1] [1] [0;1] [1] [1;0;0;1] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14520_10 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA0LD_1RE1RE_1LF---_1RE0LB_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14520_11 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA0RD_---1LE_1LF1LF_1RE0LB_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14520_12 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA1LD_0LE0LB_0RF1RG_1RE---_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14520_13 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA1LD_0RE0LB_0RF1LF_0LB---_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14520_14 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA1LD_1RE0LB_1LC1RF_---1LC_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.
