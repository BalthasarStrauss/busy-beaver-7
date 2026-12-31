(* SBC7_14531.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14531) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14531_00 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD0RA_1LF1RE_0RD---_0LG0LB_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A G [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14531_01 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD0RA_1LF1RE_0RD---_0LG0RA_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A G [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14531_02 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD0RA_1LF1RE_0RD---_0LG0RC_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A G [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14531_03 : ~halts (TM_from_str "1RB0RA_1RC1RG_0RD0LE_0LE0LC_1LF1RC_1RA1LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_14531_04 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0LA_1LA0LE_1LF0RE_0LC---_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LG_1RD0RA_1RA0RE_1RF0LE_0RC---_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_14531_05 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0LB_0LF0LE_0RA0LC_1RE1LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_14531_06 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0LB_1LF0LE_0RA0LC_1RA0RE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [1] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_14531_07 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0LC_0LE1LC_1RF0RD_1RA0LE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_14531_08 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0LC_0LE1LC_1RF1RF_1RA0LC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_14531_09 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0LC_0LE1LC_1RF1RF_1RA0LE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_14531_10 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0LC_0LF1LE_1RA0LC_1RD1RE_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_14531_11 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0LF_0LF0LE_0RA0LC_1RE1LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_14531_12 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0LF_0LF0LE_0RA1LB_1RE1LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_14531_13 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0RE_0LF0LE_0RA0LC_1RE1LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_14531_14 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0RE_1LF0LE_0RA0LC_1RA0RE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [1] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.
