(* SBC7_12607.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12607) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12607_00 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE0LD_1LB---_0RF0RA_1RA---_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_0RE0RD_1RB---_0LF0LA_1LA---_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12607_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LD_1LE1RE_1LF0LC_1LG0RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RD_1RE1LE_1RF0RC_1RG0LA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_12607_02 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE0LG_0LF1RC_1LC0RB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12607_03 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RG0LD_0LE1RC_1RF0LF_0RA1RB_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_12607_04 : ~halts (TM_from_str "1RB0RA_1RC1RE_1RD0RA_0LE0RC_0RA0LF_1LD1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12607_05 : ~halts (TM_from_str "1RB0RA_1RC1RE_1RD1LC_1LB0RF_1LA0LC_0RG1LD_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12607_06 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE0RB_1LB---_0RG0RE_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12607_07 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE1LF_1LB---_0RG0RE_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12607_08 : ~halts (TM_from_str "1RB0RB_0LC1RG_1LD1RC_1RE0LC_0RB1RF_1RG---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100010 d1=000010 d1a=- *)
Lemma sbc7_12607_09 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RF_1LE---_1LA0LF_0RA0LG_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [1] [0] [0] [0] [1;0;0;0;1;0] [0;0;0;0;1;0] [0;0;1;1;0;1] (@nil Sym) [1;0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12607_10 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RE_0LE1RD_0RF0LB_0LA1RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12607_11 : ~halts (TM_from_str "1RB0RB_1LC1LE_0RF0LD_1LA---_0LG1RA_1RB0LC_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RE_0LF0RD_1RA---_0RG1LA_1LB0RC_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12607_12 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA1LD_1LA0LF_0RC0RB_0LE1LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA1RD_1RA0RF_0LC0LB_0RE1RG_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12607_13 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE0RD_0RB0LD_1RA1RD_0RC1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12607_14 : ~halts (TM_from_str "1RB0RB_1RC---_0RD0LG_1LD1LE_0LA0LF_1LE1LG_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_0LD0RG_1RD1RE_0RA0RF_1RE1RG_1RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
