(* SBC7_19619.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19619) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19619_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RF_1RE0LE_1LA1LG_0RD0RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19619_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RG_0RE0LE_0RF1LF_0LC---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_19619_02 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA0RG_0LE1RE_0RF0RD_1LC---_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G C [0] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_19619_03 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA0RG_0LE1RE_0RF0RF_1LC---_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G C [0] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_19619_04 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA0RG_0LE1RE_1RD0RF_1LC---_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G C [0] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_19619_05 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA1RF_1LC0LE_1LC0LG_0RB0RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_19619_06 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA1RF_1LC0LE_1LC0RG_0RB0RE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=- *)
Lemma sbc7_19619_07 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD---_1LE0RG_0LF1RC_1LA0LE_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LC_0LD---_1RE0LG_0RF1LC_1RA0RE_0RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19619_08 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD0LA_0LE0RA_1LF---_1RD1LG_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19619_09 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD0LE_1LB0RA_0LG1LF_1RD1RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19619_10 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD0LE_1LB0RE_0LG1LF_1RD0RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19619_11 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD0LE_1LB0RE_0LG1LF_1RF0RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D B [1] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_19619_12 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD0RB_1RE1LG_1LF1LE_1LA0LE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C B [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_19619_13 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD0RB_1RE1RG_1LF1LE_1LA0LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B C [1] [0] [1] [0] [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19619_14 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA0LE_1LF0LA_0RE1RB_1LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA0RE_1RF0RA_0LE1LB_1RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
