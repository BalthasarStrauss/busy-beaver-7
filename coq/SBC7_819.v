(* SBC7_819.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 819) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_819_00 : ~halts (TM_from_str "1RB---_1LC1LG_0LD0RD_1RF1LE_0LF1LA_0RB0LC_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RD0LD_1LF1RE_0RF1RA_0LB0RC_1LF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_819_01 : ~halts (TM_from_str "1RB---_1LC1LG_0LD0RD_1RF1LE_0LF1LA_0RG0LC_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RD0LD_1LF1RE_0RF1RA_0LG0RC_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_819_02 : ~halts (TM_from_str "1RB---_1LC1LG_0LD0RD_1RF1LE_0LF1LA_0RG0LC_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RD0LD_1LF1RE_0RF1RA_0LG0RC_1RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_819_03 : ~halts (TM_from_str "1RB---_1LC1LG_0LE1RD_0RF0RB_0RA1LF_0LB0RC_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_819_04 : ~halts (TM_from_str "1RB---_1LC1LG_0RF0LD_0LE1LA_1RC1LG_1LD0RD_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0LF0RD_0RE1RA_1LC1RG_1RD0LD_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_819_05 : ~halts (TM_from_str "1RB---_1LC1LG_1LA0RD_1LF1RE_0RD0LF_0LB0RB_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RA0LD_1RF1LE_0LD0RF_0RB0LB_0RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_819_06 : ~halts (TM_from_str "1RB---_1LC1LG_1LA0RD_1LF1RE_0RD0LF_0LB0RC_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RA0LD_1RF1LE_0LD0RF_0RB0LC_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_819_07 : ~halts (TM_from_str "1RB---_1LC1LG_1LA0RD_1LF1RE_0RD0LF_0LB1RB_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RA0LD_1RF1LE_0LD0RF_0RB1LB_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_819_08 : ~halts (TM_from_str "1RB---_1LC1LG_1LA0RD_1LF1RE_0RD0LF_0LB1RB_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RA0LD_1RF1LE_0LD0RF_0RB1LB_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_819_09 : ~halts (TM_from_str "1RB---_1LC1LG_1LA0RD_1LF1RE_0RD0LF_0LB1RB_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RA0LD_1RF1LE_0LD0RF_0RB1LB_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_819_10 : ~halts (TM_from_str "1RB---_1LC1LG_1LA0RD_1LF1RE_0RD0LF_0LB1RB_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RA0LD_1RF1LE_0LD0RF_0RB1LB_0RE1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_819_11 : ~halts (TM_from_str "1RB---_1LC1LG_1LA1LD_0RE0LF_1LF1RD_0LB0RC_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RA1RD_0LE0RF_1RF1LD_0RB0LC_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_819_12 : ~halts (TM_from_str "1RB---_1LC1LG_1LA1LD_0RE0LF_1LF1RD_0LB0RC_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RA1RD_0LE0RF_1RF1LD_0RB0LC_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_819_13 : ~halts (TM_from_str "1RB---_1LC1LG_1LA1LD_0RE1RD_1LF1RD_0LB0LF_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RA1RD_0LE1LD_1RF1LD_0RB0RF_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_819_14 : ~halts (TM_from_str "1RB---_1LC1LG_1LA1LD_0RE1RD_1LF1RD_0LB0LF_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RA1RD_0LE1LD_1RF1LD_0RB0RF_0RF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
