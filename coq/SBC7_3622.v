(* SBC7_3622.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3622) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3622_00 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LF0RD_0RB0LE_0RB---_1RD0LA_0RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3622_01 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LF0RD_0RB0LE_0RB---_1RD0LA_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3622_02 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LF0RD_0RB0LE_0RB---_1RD0LA_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3622_03 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LF0RD_0RB0LE_0RB---_1RE0LA_0RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3622_04 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LF0RD_0RB0LE_0RB---_1RE0LA_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3622_05 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LF0RD_0RB0LE_0RB---_1RE0LA_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3622_06 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LF0RD_0RB1RE_0LF---_1RD0LD_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3622_07 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LF1RD_---0LE_0RG0LC_1RG1LB_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_0RF1LD_---0RE_0LG0RC_1LG1RB_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3622_08 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LF1RD_0LF0RE_1LD0RC_0RA1LF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3622_09 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LF1RD_0RE1LE_0RA0LC_1RE0LA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3622_10 : ~halts (TM_from_str "1RB0LE_1LC1RG_0RC1RD_1LA0RB_1LF0RA_0LA0LF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_0LC1LD_1RA0LB_1RF0LA_0RA0RF_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_3622_11 : ~halts (TM_from_str "1RB0LE_1LC1RG_0RD1LD_0RA0LE_0LF0RD_1LA0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_3622_12 : ~halts (TM_from_str "1RB0LE_1LC1RG_0RF0LD_0LE0RE_1RC0LA_0RB0LA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_3622_13 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LA0RD_0LC1RE_1LF0RA_0LD0LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_1RA0LD_0RC1LE_1RF0LA_0RD0RD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_3622_14 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LA0RD_0LC1RE_1LF0RA_1RF0LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LG_1RA0LD_0RC1LE_1RF0LA_1LF0RD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.
