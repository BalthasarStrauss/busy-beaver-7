(* SBC7_14821.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14821) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14821_00 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LE1RD_1LC1LE_0LF0LC_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14821_01 : ~halts (TM_from_str "1RB0RE_0LC1RF_1RA1RD_1LE0LG_0LF0LD_0RA0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14821_02 : ~halts (TM_from_str "1RB0RE_0LC1RF_1RB1RD_1LE0RB_0LF0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14821_03 : ~halts (TM_from_str "1RB0RE_0LC1RF_1RD0LC_1LE---_0RG0LF_1RG0RD_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14821_04 : ~halts (TM_from_str "1RB0RE_0LC1RF_1RD0RB_1LE0RB_0LF0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_14821_05 : ~halts (TM_from_str "1RB0RE_0LC1RF_1RD1LC_1RA1LE_---0LB_1LA0RG_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [1] [0] [1] [0] [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14821_06 : ~halts (TM_from_str "1RB0RE_0LC1RF_1RD1LC_1RE0LA_1LF1RG_0LC---_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14821_07 : ~halts (TM_from_str "1RB0RE_0LC1RG_0LD1RC_1RF0RE_1LB1RB_1RA---_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14821_08 : ~halts (TM_from_str "1RB0RE_0LC1RG_0LF1RD_1LE---_0RA0LB_1RG1RA_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14821_09 : ~halts (TM_from_str "1RB0RE_0LC1RG_0LF1RD_1LE---_0RA0LB_1RG1RB_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E G [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14821_10 : ~halts (TM_from_str "1RB0RE_0LC1RG_0RE0LD_1LE---_1RF0LB_1LC1RG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LG_0LE0RD_1RE---_1LF0RB_1RC1LG_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=00 d1=11 d1a=01 *)
Lemma sbc7_14821_11 : ~halts (TM_from_str "1RB0RE_0LC1RG_1LA1LD_1RA1LC_0RF0LA_1RD1RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [0] [1] [0] [0;0] [1;1] [1;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=00 d1=11 d1a=01 *)
Lemma sbc7_14821_12 : ~halts (TM_from_str "1RB0RE_0LC1RG_1LA1LD_1RA1LC_0RF0LA_1RD1RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [0] [1] [0] [0;0] [1;1] [1;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14821_13 : ~halts (TM_from_str "1RB0RE_0LC1RG_1LD0LB_1LE0LA_1LF1RE_0RE0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LG_1RD0RB_1RE0RA_1RF1LE_0LE0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14821_14 : ~halts (TM_from_str "1RB0RE_0LC1RG_1LD0LB_1LE0LA_1LF1RE_1LG0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LG_1RD0RB_1RE0RA_1RF1LE_1RG0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
