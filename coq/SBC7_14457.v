(* SBC7_14457.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14457) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14457_00 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RF_1LA0LE_---1LD_1LF1RG_0LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14457_01 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RF_1LA1LE_---0RF_0RG0LC_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14457_02 : ~halts (TM_from_str "1RB0LG_1RC1RB_1RD1RE_1LE1RF_0RB1RD_0LA---_1LE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14457_03 : ~halts (TM_from_str "1RB0LG_1RC1RB_1RD1RF_1RE1LF_0LD---_0RB1RA_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14457_04 : ~halts (TM_from_str "1RB0LG_1RC1RB_1RD1RF_1RE1LF_0LD---_0RB1RA_1RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14457_05 : ~halts (TM_from_str "1RB0LG_1RC1RC_0RD0LG_1LD1LE_0LA1LF_0RD---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LC_0LD0RG_1RD1RE_0RA1RF_0LD---_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_14457_06 : ~halts (TM_from_str "1RB0LG_1RC1RC_0RD0LG_1LD1LE_0LA1LF_0RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LC_0LD0RG_1RD1RE_0RA1RF_0LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1;0] [1] [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111 d1=101 d1a=- *)
Lemma sbc7_14457_07 : ~halts (TM_from_str "1RB0LG_1RC1RC_0RD0RG_1RE1LF_1LD0RB_1RA1LE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [1] [0] [1] [0] [1;1;1] [1;0;1] [1;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14457_08 : ~halts (TM_from_str "1RB0LG_1RC1RC_1RD0RC_0RE---_1LF0RA_0LA0RC_1LF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B D [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14457_09 : ~halts (TM_from_str "1RB0LG_1RC1RC_1RD0RC_0RE---_1LF0RA_0LA1LB_1LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B D [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14457_10 : ~halts (TM_from_str "1RB0LG_1RC1RC_1RD0RC_0RE---_1LF0RA_0LA1LB_1LF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B D [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14457_11 : ~halts (TM_from_str "1RB0LG_1RC1RC_1RD0RC_0RE1LG_0RF0RA_0LG---_1LC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B D [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14457_12 : ~halts (TM_from_str "1RB0LG_1RC1RC_1RD0RC_0RE1LG_1RF0RA_1LE---_1LC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B D [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_14457_13 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LB0LF_0RE---_1LF0RA_0LA1RA_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B D [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_14457_14 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LB0RE_1LE0RA_0LA1RF_---0RD_1LE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.
