(* SBC7_13547.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13547) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13547_00 : ~halts (TM_from_str "1RB0LC_1LC1RF_0RA0LD_1LE---_1RB0LG_1LG1LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0LA0RD_1RE---_1LB0RG_1RG1RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13547_01 : ~halts (TM_from_str "1RB0LC_1LC1RF_0RE0LD_1LE---_1RB0LG_1LG1LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0LE0RD_1RE---_1LB0RG_1RG1RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13547_02 : ~halts (TM_from_str "1RB0LC_1LC1RF_0RF0LD_0LE1RC_1RF0LF_0RA0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13547_03 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LA1RD_1LA0RE_1RC1RG_1RC---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13547_04 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LA1RD_1LA0RE_1RD1RG_1RD---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13547_05 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LE1RD_1RA1LE_---0LF_0RG1LG_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13547_06 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LG0LD_0LE0RF_1RF0LF_0RA0LF_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_13547_07 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LG0LD_1LE---_0LF1LF_0RA0LF_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_13547_08 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LG0LD_1LE---_1RE1LF_0RA0LF_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13547_09 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RA0LD_0LE1LC_1RE1RF_0RG---_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F A [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13547_10 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RE1LD_0LB0LG_1LF0RA_0RE0RC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13547_11 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RE1LD_0LC1LE_0RB0LA_0RA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13547_12 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RE1RD_0LA1LA_0RB0LD_0RG---_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13547_13 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RE1RD_0LA1LA_0RB0LD_0RG---_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13547_14 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RE1RD_0LA1LA_0RB0LD_0RG---_1LG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
