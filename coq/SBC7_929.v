(* SBC7_929.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 929) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_929_00 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0RF_1LB0RE_0RC1RG_1RG1RA_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_929_01 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0RF_1RE0LD_1LB0LA_1RG0LA_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_929_02 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0RF_1RE0LD_1LB0LA_1RG1RD_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_929_03 : ~halts (TM_from_str "1RB---_1RC0LE_0LD1LA_0RG0LE_0LF0RF_1RD1LC_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0RD1RA_0LG0RE_0RF0LF_1LD1RC_1RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_929_04 : ~halts (TM_from_str "1RB---_1RC0LE_0LD1RD_0RG1LB_0LF1LC_1RA1RF_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_929_05 : ~halts (TM_from_str "1RB---_1RC0LE_0LD1RD_0RG1LB_0LF1RC_1RA1RF_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_929_06 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0LB_0LE1RD_1LF0RB_0LB1LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0LD0RB_0RE1LD_1RF0LB_0RB1RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_929_07 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0LB_0LE1RD_1LF0RB_0LB1LG_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0LD0RB_0RE1LD_1RF0LB_0RB1RG_1RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_929_08 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0LD_0LE0RG_1LF1LG_0LB1LF_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0LD0RD_0RE0LG_1RF1RG_0RB1RF_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_929_09 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0LE_1LE1LA_0LF0RB_1RC1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0LD0RE_1RE1RA_0RF0LB_1LC1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_929_10 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0LE_1LE1RC_0LF0RB_1RC1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0LD0RE_1RE1LC_0RF0LB_1LC1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_929_11 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0LE_1LE1RC_0LF0RF_1RC1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0LD0RE_1RE1LC_0RF0LF_1LC1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_929_12 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0LF_1RE0RC_1RF1RB_0LG0LC_1LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_929_13 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RB_1LA0RB_1LG1LF_0LB1LE_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LB_1RA0LB_1RG1RF_0RB1RE_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_929_14 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RC_1LA0RB_1LA1RF_1LG0LE_1RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
