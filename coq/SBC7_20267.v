(* SBC7_20267.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20267) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20267_00 : ~halts (TM_from_str "1RB1RE_1RC1RB_1LD0RG_1LA1LE_0LC0RF_---0LC_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20267_01 : ~halts (TM_from_str "1RB1RE_1RC1RC_1RD---_1LE1RE_0RG0LF_1LA1LE_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20267_02 : ~halts (TM_from_str "1RB1RE_1RC1RC_1RD0RG_1LE1RE_0RC0LF_1LA1LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20267_03 : ~halts (TM_from_str "1RB1RE_1RC1RC_1RD0RG_1LE1RE_0RC0LF_1LA1LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20267_04 : ~halts (TM_from_str "1RB1RE_1RC1RD_0RD---_1LD1RE_0RG0LF_0LB1LF_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=001111 d1a=001 *)
Lemma sbc7_20267_05 : ~halts (TM_from_str "1RB1RE_1RC1RD_1LD1LG_1LA1LE_0LG0RF_---0LE_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LD_1RD1RG_1RA1RE_0RG0LF_---0RE_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [1] [1] [0;1;0] [1] [1;1;0;1;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20267_06 : ~halts (TM_from_str "1RB1RE_1RC1RD_1RD---_0RE0RA_1LF0LG_0RE1LF_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20267_07 : ~halts (TM_from_str "1RB1RE_1RC1RE_0LD---_1LE1RD_1RG0LF_0RC1LG_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_20267_08 : ~halts (TM_from_str "1RB1RE_1RC1RE_0LD---_1LE1RD_1RG0LF_0RF1LG_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A E [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20267_09 : ~halts (TM_from_str "1RB1RE_1RC1RE_0LD---_1LE1RD_1RG0LF_0RG1LG_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20267_10 : ~halts (TM_from_str "1RB1RE_1RC1RE_0LD---_1LE1RD_1RG0LF_1LE1LG_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_20267_11 : ~halts (TM_from_str "1RB1RE_1RC1RE_1LD---_0RE1LA_1RG0LF_1LE1LG_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A E [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20267_12 : ~halts (TM_from_str "1RB1RE_1RC1RE_1LD---_0RE1LB_1RG0LF_1LE1LG_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_20267_13 : ~halts (TM_from_str "1RB1RE_1RC1RE_1RD0RB_1LC1RA_1LF0LG_---0LE_0LD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_20267_14 : ~halts (TM_from_str "1RB1RE_1RC1RG_0LD1RE_1LA0LE_0RF0RF_1LC0RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E B [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.
