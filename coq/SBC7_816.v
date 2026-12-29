(* SBC7_816.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 816) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_816_00 : ~halts (TM_from_str "1RB---_1LC1LF_1LA0LD_0LE0RD_1LC0RG_1RE1RF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_816_01 : ~halts (TM_from_str "1RB---_1LC1LF_1LA0LD_0LE1LC_1LC0RG_1RE1RF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_816_02 : ~halts (TM_from_str "1RB---_1LC1LF_1LA0LD_0RE0LG_0RF1LC_1LG1RE_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RA0RD_0LE0RG_0LF1RC_1RG1LE_0RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_816_03 : ~halts (TM_from_str "1RB---_1LC1LF_1LA0LD_0RE0LG_0RF1LC_1LG1RE_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RA0RD_0LE0RG_0LF1RC_1RG1LE_0RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_816_04 : ~halts (TM_from_str "1RB---_1LC1LF_1LA0LD_0RE0LG_0RF1LC_1LG1RE_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RA0RD_0LE0RG_0LF1RC_1RG1LE_0RB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_816_05 : ~halts (TM_from_str "1RB---_1LC1LF_1LA1LD_0RE1RD_1LG1LA_0LG0RD_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RA1RD_0LE1LD_1RG1RA_0RG0LD_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_816_06 : ~halts (TM_from_str "1RB---_1LC1LF_1LA1RD_0RC1LE_0LB1RE_1LG0LG_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RA1LD_0LC1RE_0RB1LE_1RG0RG_0LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_816_07 : ~halts (TM_from_str "1RB---_1LC1LF_1LA1RD_0RG0LE_0LB0RC_0LD0RC_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RA1LD_0LG0RE_0RB0LC_0RD0LC_1RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_816_08 : ~halts (TM_from_str "1RB---_1LC1LF_1LA1RD_0RG0LE_0LB0RC_0LD0RG_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RA1LD_0LG0RE_0RB0LC_0RD0LG_1RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_816_09 : ~halts (TM_from_str "1RB---_1LC1LF_1LA1RD_0RG1LE_0LB1RE_1LD0RC_1RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RA1LD_0LG1RE_0RB1LE_1RD0LC_1LE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_816_10 : ~halts (TM_from_str "1RB---_1LC1LF_1LA1RD_1LE1RD_0LB1RF_0LG0RD_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RA1LD_1RE1LD_0RB1LF_0RG0LD_0RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_816_11 : ~halts (TM_from_str "1RB---_1LC1LF_1LA1RD_1LE1RD_0LB1RF_0LG0RD_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RA1LD_1RE1LD_0RB1LF_0RG0LD_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_816_12 : ~halts (TM_from_str "1RB---_1LC1LF_1LD0LB_0LE1LG_1RD0RA_0LC1RG_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RD0RB_0RE1RG_1LD0LA_0RC1LG_1LC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_816_13 : ~halts (TM_from_str "1RB---_1LC1LF_1LD0LD_1RE1LF_0RB1RE_0LG0LC_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RD0RD_1LE1RF_0LB1LE_0RG0RC_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_816_14 : ~halts (TM_from_str "1RB---_1LC1LF_1LD1LC_0LE0LB_1LA1RG_0LF0RE_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RD1RC_0RE0RB_1RA1LG_0RF0LE_0LB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
