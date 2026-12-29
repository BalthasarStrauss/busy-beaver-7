(* SBC7_5196.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5196) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_5196_00 : ~halts (TM_from_str "1RB0RC_1LA---_0LB1RD_0RE0RC_1LF0LA_0LG0LF_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA---_0RB1LD_0LE0LC_1RF0RA_0RG0RF_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_5196_01 : ~halts (TM_from_str "1RB0RC_1LA---_0LD1RD_0RE0LF_1LF1RA_1LG0RG_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA---_0RD1LD_0LE0RF_1RF1LA_1RG0LG_1LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5196_02 : ~halts (TM_from_str "1RB0RC_1LA---_0LF0RD_0RE0LG_1LC1RF_1RD1RG_1LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5196_03 : ~halts (TM_from_str "1RB0RC_1LA---_0LF0RD_0RE1LA_1LC1RF_1RD0LG_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5196_04 : ~halts (TM_from_str "1RB0RC_1LA---_0LF0RD_0RE1LA_1LC1RF_1RD0LG_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5196_05 : ~halts (TM_from_str "1RB0RC_1LA---_0LF0RD_0RE1LA_1LF1RG_0LG1RA_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_5196_06 : ~halts (TM_from_str "1RB0RC_1LA---_0LG1RD_1LE1RE_0RG1LF_1LG0RA_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [0;1;1] [1;1;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5196_07 : ~halts (TM_from_str "1RB0RC_1LA---_0RD0LC_1LE1RG_0LF0RC_1RC0LC_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5196_08 : ~halts (TM_from_str "1RB0RC_1LA---_0RD0LD_1LE1RG_0LF0RC_1RC1LE_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5196_09 : ~halts (TM_from_str "1RB0RC_1LA---_0RD0LD_1LE1RG_0LF0RC_1RC1RB_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5196_10 : ~halts (TM_from_str "1RB0RC_1LA---_0RD0RD_1RE0LE_1LF0RG_1LD0LE_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5196_11 : ~halts (TM_from_str "1RB0RC_1LA---_0RE0RD_1RC1RA_1RF0LG_0LE1RD_1LE1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5196_12 : ~halts (TM_from_str "1RB0RC_1LA---_0RE1RD_1RE0LF_1LD0RG_1LD1LE_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5196_13 : ~halts (TM_from_str "1RB0RC_1LA---_0RE1RD_1RE0LF_1LD0RG_1LD1LF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5196_14 : ~halts (TM_from_str "1RB0RC_1LA---_0RE1RD_1RE0LF_1LD0RG_1LD1LF_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
