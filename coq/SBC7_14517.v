(* SBC7_14517.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14517) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14517_00 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RA1LD_1RE0LB_---1LD_1LB0RG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14517_01 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RA1LD_1RE0LB_0RG1LD_0RD0RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011101 d1=000101 d1a=- *)
Lemma sbc7_14517_02 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RB0LD_1LE0LC_1LB---_1RG1LA_0RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1LB0RD_1RE0RC_1RB---_1LG1RA_0LD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [1] [0] [1] [0] [0;1;1;1;0;1] [0;0;0;1;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14517_03 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RB0LD_1LE1LC_1LB0LG_0RE1LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1LB0RD_1RE1RC_1RB0RG_0LE1RA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D C [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14517_04 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RD0LD_0LE---_1RF0LF_0RA0LG_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14517_05 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RE1LD_0LB0LB_---0RA_0RG0LB_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14517_06 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RE1LD_0LB0LF_0RG0RA_0RD0RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14517_07 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RE1LD_0RE0LD_1RD0LB_0RA0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14517_08 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RE1LD_0RE0LD_1RD0LB_0RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_14517_09 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RE1LD_0RE0LD_1RD0LB_1LG0LF_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14517_10 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RE1LD_1RC0LB_---0RA_0RG0LB_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14517_11 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RE1LD_1RC0LB_---0RA_0RG0RG_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14517_12 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RE1LD_1RC0LB_0LA0RA_0RD0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14517_13 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RE1LD_1RC0LB_0LA0RA_0RD0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14517_14 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RE1LD_1RC0LB_0LA1RE_0RD0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.
