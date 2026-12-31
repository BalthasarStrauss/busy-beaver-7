(* SBC7_14000.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14000) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14000_00 : ~halts (TM_from_str "1RB0LE_0RC1RG_0LD0RE_1RE0LB_0RF1LD_1LD1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14000_01 : ~halts (TM_from_str "1RB0LE_0RC1RG_0LD0RE_1RE1RG_0RF0LE_1LC1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14000_02 : ~halts (TM_from_str "1RB0LE_0RC1RG_0LD0RE_1RE1RG_0RF1LC_1LC1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14000_03 : ~halts (TM_from_str "1RB0LE_0RC1RG_0LD1RF_1LE0RC_1LB0LA_1RG---_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [0] [0;1;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14000_04 : ~halts (TM_from_str "1RB0LE_0RC1RG_0RD0LE_1RE0RC_0LF1RB_1LA1RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14000_05 : ~halts (TM_from_str "1RB0LE_0RC1RG_0RD1RG_1RE0RC_0LF1RB_1LA1RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14000_06 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD0LA_1RE1RC_1LC0RF_1LG0RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [0] [1;0] [0] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=111 d1=110 d1a=- *)
Lemma sbc7_14000_07 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD0RA_1LE0LF_1LF1LD_0LA0RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_1RD0LA_1RE0RF_1RF1RD_0RA0LC_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [0] [1] [1;1;1] [1;1;0] [1;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14000_08 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD0RE_1LE1RA_1RB1LF_1LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_1RD0LE_1RE1LA_1LB1RF_1RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14000_09 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD0RF_0LA---_0RC1RD_1LA0RE_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14000_10 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1LE_0LA---_0RF0RG_0LB1RA_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14000_11 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1LE_0LA---_0RF0RG_0RG1RA_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110101 d1=101101 d1a=1 *)
Lemma sbc7_14000_12 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1LF_1LA---_1RB0RE_0LB1LG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LG_1RD1RF_1RA---_1LB0LE_0RB1RG_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A B [1] [1] [1;0;0] [1] [1;1;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14000_13 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RA_0LA0RA_0RF1LE_0LB1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14000_14 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RA_0LA0RA_0RF1LE_0LG1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
