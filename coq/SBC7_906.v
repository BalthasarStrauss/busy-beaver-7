(* SBC7_906.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 906) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_906_00 : ~halts (TM_from_str "1RB---_1RC0LB_1LD0RB_0RF0LE_1LF0RB_1RC0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RB_1RD0LB_0LF0RE_1RF0LB_1LC0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_906_01 : ~halts (TM_from_str "1RB---_1RC0LB_1LD0RB_0RG0LE_1LG0RF_0LD0LA_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RB_1RD0LB_0LG0RE_1RG0LF_0RD0RA_1LC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_906_02 : ~halts (TM_from_str "1RB---_1RC0LB_1LD0RE_1RE1LB_0LC1RF_1LB0RG_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_906_03 : ~halts (TM_from_str "1RB---_1RC0LB_1LD0RE_1RE1LB_1RA1RF_0RE0RG_1LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_906_04 : ~halts (TM_from_str "1RB---_1RC0LB_1LD1LA_1RE0LC_0LB0RF_1RG0LD_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_906_05 : ~halts (TM_from_str "1RB---_1RC0LB_1LD1LA_1RE0LC_0LB0RF_1RG0LE_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_906_06 : ~halts (TM_from_str "1RB---_1RC0LB_1LD1LA_1RE0LC_0LB0RF_1RG1LA_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_906_07 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RD_1RF1LE_0LF1LA_0RG0LC_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_0RD0LD_1LF1RE_0RF1RA_0LG0RC_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_906_08 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RD_1RF1LE_0LF1LA_0RG0LC_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_0RD0LD_1LF1RE_0RF1RA_0LG0RC_1RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_906_09 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RF_0RG0LE_1LB1LA_1LD0RF_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_0RD0LF_0LG0RE_1RB1RA_1RD0LF_1RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=000111 d1a=0001 *)
Lemma sbc7_906_10 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RF_1LE1RD_1LG0LF_0RA0LC_1RG0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;0;0;1;1;1] [0;0;1;0;0;1] [0;0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_906_11 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RF_1LE1RD_1RE1RF_0RA1LG_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_906_12 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RF_1LE1RD_1RE1RF_0RA1LG_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_906_13 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RF_1LE1RD_1RE1RF_0RA1LG_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_906_14 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RF_1LE1RD_1RF0LB_0RA0LG_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.
