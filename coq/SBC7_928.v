(* SBC7_928.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 928) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_928_00 : ~halts (TM_from_str "1RB---_1RC0LD_1RD1RC_1LE0RG_1LA0LF_0LD1LB_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_928_01 : ~halts (TM_from_str "1RB---_1RC0LD_1RD1RG_1LE0RC_1LF0LD_0LA1LF_0LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_928_02 : ~halts (TM_from_str "1RB---_1RC0LD_1RD1RG_1LE0RC_1RF0LD_0LA1LF_0LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_928_03 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0LE_1LE0RD_0LF0RA_1RB1LG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0RD0RE_1RE0LD_0RF0LA_1LB1RG_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_928_04 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0LE_1LE0RD_0LF0RF_1RB1LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0RD0RE_1RE0LD_0RF0LF_1LB1RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_928_05 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0RD_1RF1RE_1LB1LE_0RA0RG_0RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_928_06 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0RD_1RF1RE_1LB1LE_0RA0RG_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_928_07 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0RE_1LA1LD_1LG1RF_0LF0RB_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0RD0LE_1RA1RD_1RG1LF_0RF0LB_1RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_928_08 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LC_1RD1LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_928_09 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LC_1RD1LG_1RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_928_10 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0RF_1LB0RE_0RC1RD_0RG1RA_1LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_928_11 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0RF_1LB0RE_0RC1RD_0RG1RA_1LC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_928_12 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0RF_1LB0RE_0RC1RD_1RG1RA_0LE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_928_13 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0RF_1LB0RE_0RC1RD_1RG1RA_0RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_928_14 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0RF_1LB0RE_0RC1RD_1RG1RA_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
