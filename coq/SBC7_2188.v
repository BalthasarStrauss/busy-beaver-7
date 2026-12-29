(* SBC7_2188.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2188) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_2188_00 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LD1RF_1LB1LE_1LF0RG_0RE---_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RD1LF_1RB1RE_1RF0LG_0LE---_1RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2188_01 : ~halts (TM_from_str "1RB0LC_1LA1LD_1RD0LG_0RE0RD_0RA1RF_1LC1LD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2188_02 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD---_0RE0LB_1LF0LD_1RG0RD_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD---_0LE0RB_1RF0RD_1LG0LD_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2188_03 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD---_1RE0LB_0RF0LD_1RG0RD_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD---_1LE0RB_0LF0RD_1LG0LD_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2188_04 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD0LB_1RE0LD_1RF0RB_0RE0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_2188_05 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD0LD_1LB---_0LB1RF_0RG0RF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD0RD_1RB---_0RB1LF_0LG0LF_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2188_06 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD0LD_1LB---_1RG1RF_0RA0RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD0RD_1RB---_1LG1LF_0LA0LF_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2188_07 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD0LD_1LB0LG_1RC1RF_0RA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD0RD_1RB0RG_1LC1LF_0LA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2188_08 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD0LG_1LB0LB_1LD0RF_1RE1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD0RG_1RB0RB_1RD0LF_1LE1LF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2188_09 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD0LG_1LB0LB_1LD0RF_1RE1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD0RG_1RB0RB_1RD0LF_1LE1LF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2188_10 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD0LG_1LB0LB_1LD0RF_1RE1RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD0RG_1RB0RB_1RD0LF_1LE1LF_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2188_11 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD0LG_1RE0LB_1LD0RF_0RC1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD0RG_1LE0RB_1RD0LF_0LC1LD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2188_12 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD0LG_1RE0LB_1LD0RF_1RE1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD0RG_1LE0RB_1RD0LF_1LE1LD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2188_13 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD0LG_1RE0LB_1LD0RF_1RE1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD0RG_1LE0RB_1RD0LF_1LE1LF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2188_14 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD0LG_1RE0LB_1LD0RF_1RE1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD0RG_1LE0RB_1RD0LF_1LE1LF_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
