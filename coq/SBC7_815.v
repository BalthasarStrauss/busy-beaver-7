(* SBC7_815.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 815) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_815_00 : ~halts (TM_from_str "1RB---_1LC1LF_0LF1LD_1RE0LC_1LF0RC_0RD0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RF1RD_1LE0RC_1RF0LC_0LD0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_815_01 : ~halts (TM_from_str "1RB---_1LC1LF_0LG0LD_1LE1LC_1LA1RG_0LD0RE_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RG0RD_1RE1RC_1RA1LG_0RD0LE_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_815_02 : ~halts (TM_from_str "1RB---_1LC1LF_0LG0RD_1LE1RD_1LB1RC_0LB0LE_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RG0LD_1RE1LD_1RB1LC_0RB0RE_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_815_03 : ~halts (TM_from_str "1RB---_1LC1LF_0LG0RD_1LE1RD_1LB1RC_0LB0LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RG0LD_1RE1LD_1RB1LC_0RB0RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_815_04 : ~halts (TM_from_str "1RB---_1LC1LF_0RD1RC_1LE1LA_0LB0RG_0LG0RC_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0LD1LC_1RE1RA_0RB0LG_0RG0LC_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_815_05 : ~halts (TM_from_str "1RB---_1LC1LF_0RE0LD_0LB1LB_1RF1RE_0RG0RC_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_815_06 : ~halts (TM_from_str "1RB---_1LC1LF_0RE0LD_1LB1LE_1LC1LA_1LD1RG_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0LE0RD_1RB1RE_1RC1RA_1RD1LG_0LE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_815_07 : ~halts (TM_from_str "1RB---_1LC1LF_0RE0LD_1LE1LG_0LF0RA_1RA0RG_0LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_815_08 : ~halts (TM_from_str "1RB---_1LC1LF_0RE0RD_0LB0RC_1LA1RC_0LG0LB_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0LE0LD_0RB0LC_1RA1LC_0RG0RB_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_815_09 : ~halts (TM_from_str "1RB---_1LC1LF_0RE0RD_0RG0LB_1RA0LF_1LD0LF_1RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_815_10 : ~halts (TM_from_str "1RB---_1LC1LF_0RE0RD_0RG0LB_1RA0LF_1LD1LC_1RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_815_11 : ~halts (TM_from_str "1RB---_1LC1LF_0RF0LD_0LE0RB_1RC1LG_1LD1RC_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0LF0RD_0RE0LB_1LC1RG_1RD1LC_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_815_12 : ~halts (TM_from_str "1RB---_1LC1LF_0RF0LD_0LE0RD_1RC1LG_1LD0RD_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0LF0RD_0RE0LD_1LC1RG_1RD0LD_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_815_13 : ~halts (TM_from_str "1RB---_1LC1LF_0RF0LD_0LE0RE_1RC1LG_1LD1LE_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0LF0RD_0RE0LE_1LC1RG_1RD1RE_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_815_14 : ~halts (TM_from_str "1RB---_1LC1LF_0RF0LD_0LE0RE_1RC1LG_1LD1RC_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0LF0RD_0RE0LE_1LC1RG_1RD1LC_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
