(* SBC7_3651.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3651) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3651_00 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD0LB_1LE0LA_0LF0LF_0LG1LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_0LD0RB_1RE0RA_0RF0RF_0RG1RD_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3651_01 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD0LB_1LE0LA_0LF0LF_1LG1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_0LD0RB_1RE0RA_0RF0RF_1RG1RD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3651_02 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD0LB_1LE0LA_0LF0LF_1LG1LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_0LD0RB_1RE0RA_0RF0RF_1RG1RD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3651_03 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD0LB_1LE0LA_0LF0LF_1LG1LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_0LD0RB_1RE0RA_0RF0RF_1RG1RD_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3651_04 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD0LB_1LE0LA_0LF0LF_1LG1LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_0LD0RB_1RE0RA_0RF0RF_1RG1RD_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3651_05 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD0LB_1LE0LA_0LF0LF_1LG1LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_0LD0RB_1RE0RA_0RF0RF_1RG1RD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3651_06 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD0LB_1LE1RC_0LF1RG_1RC1LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LB_0LD0RB_1RE1LC_0RF1LG_1LC1RD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3651_07 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD0RD_1RE0RF_1LD0LC_1LA0LG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3651_08 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD0RF_0LE1RE_1LA0LE_1RG---_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3651_09 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD0RG_0LE0RA_1LF1RC_1LA1RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3651_10 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD0RG_1LC1RE_1LF1LF_1LA0RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_3651_11 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD0RG_1LC1RE_1LF1LF_1LA1RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3651_12 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD0RG_1RE0LC_1LF1LF_1LA0RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_3651_13 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD0RG_1RE0LC_1LF1LF_1LA1RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3651_14 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD0RG_1RE0RA_1LF0LC_1LA0RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
