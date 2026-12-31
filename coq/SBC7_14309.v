(* SBC7_14309.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14309) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=- *)
Lemma sbc7_14309_00 : ~halts (TM_from_str "1RB0LG_0LC---_0LE1LD_1LC0LA_1RF0RC_1RG0LD_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_0RE1RD_1RC0RA_1LF0LC_1LG0RD_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A D [1] [0] [1;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_14309_01 : ~halts (TM_from_str "1RB0LG_0LC---_0LF0LD_0RE0LB_1LB1RG_1RG1LE_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_0RF0RD_0LE0RB_1RB1LG_1LG1RE_0LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [1] [0] [0;0;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14309_02 : ~halts (TM_from_str "1RB0LG_0LC---_0LF0RD_0RE1LA_1LF1RG_1RD1RA_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14309_03 : ~halts (TM_from_str "1RB0LG_0LC---_0LF1RD_0RE0LA_1LC0RC_1RB1LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_0RF1LD_0LE0RA_1RC0LC_1LB1RE_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_14309_04 : ~halts (TM_from_str "1RB0LG_0LC---_0RE1RD_1RC0RC_1LF1RA_0LA1LC_0LC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_14309_05 : ~halts (TM_from_str "1RB0LG_0LC---_0RE1RD_1RC0RC_1LF1RA_0LA1LC_1RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14309_06 : ~halts (TM_from_str "1RB0LG_0LC---_0RF0LD_0RE1RB_1LB1RC_1LG0RD_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14309_07 : ~halts (TM_from_str "1RB0LG_0LC---_0RF1LD_0RE1RA_1LF1RC_0LG0RD_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14309_08 : ~halts (TM_from_str "1RB0LG_0LC---_0RF1RD_0RE---_1LF1RC_0LA0RD_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14309_09 : ~halts (TM_from_str "1RB0LG_0LC---_0RF1RD_0RE---_1LF1RC_0LA0RG_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14309_10 : ~halts (TM_from_str "1RB0LG_0LC---_1LA1RD_0LE1LF_0LA0RF_1RC0LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_1RA1LD_0RE1RF_0RA0LF_1LC0RE_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14309_11 : ~halts (TM_from_str "1RB0LG_0LC---_1LA1RD_0LE1LG_0LA0RF_1RC0LE_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_1RA1LD_0RE1RG_0RA0LF_1LC0RE_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14309_12 : ~halts (TM_from_str "1RB0LG_0LC---_1LC1RD_0RE0RF_1LF1RC_0LA0RD_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14309_13 : ~halts (TM_from_str "1RB0LG_0LC---_1LC1RD_0RE0RF_1LF1RC_0LA0RG_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_14309_14 : ~halts (TM_from_str "1RB0LG_0LC---_1LC1RD_1RC0RE_1LF0RA_0LA1RD_1LF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.
