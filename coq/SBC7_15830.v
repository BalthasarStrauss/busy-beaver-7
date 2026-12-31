(* SBC7_15830.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15830) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_15830_00 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0RF_1LD0LE_0LC1LF_1RA1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA0LF_1RD0RE_0RC1RF_1LA1LG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D F [1] [1] [0;1;1] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15830_01 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1LE_0RB0LA_1LF0RD_1RE1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1RE_0LB0RA_1RF0LD_1LE1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15830_02 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RF_1RA0LC_0LE0RB_0RD0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_15830_03 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LD0RA_1LB1LE_1RG0RF_---0LC_1LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_15830_04 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LD0RA_1LE1RE_1RG0RF_1LC0LF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15830_05 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LD0RB_0LE0RB_0LA1RF_0RG---_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C G [0] [1] [0;1;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15830_06 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LD0RB_1LF0LE_1LD0RC_0LG0RA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15830_07 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LD1LG_0LE0RB_0LA1RF_0RG---_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C G [0] [1] [0;1;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15830_08 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LA1RE_0LF0RC_0RD0LB_0RG0LE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C E [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15830_09 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LA1RE_0LF0RC_0RD0LB_0RG0LF_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15830_10 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LA1RE_0LF0RC_0RD0RA_0RG0LF_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_15830_11 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LA1RE_0LF0RC_0RD0RG_1LB1LC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15830_12 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LA1RF_---0LE_1LC0RA_0RG0RE_1RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15830_13 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LA1RF_---0LE_1LC0RA_0RG0RE_1RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15830_14 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LA1RF_---0LE_1LC0RA_1RG0RE_0LE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.
