(* SBC7_6648.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6648) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_6648_00 : ~halts (TM_from_str "1RB0RG_1LB1LC_0LD0LG_1LE---_1LF1RF_1RA0LC_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_0RD0RG_1RE---_1RF1LF_1LA0RC_1RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_6648_01 : ~halts (TM_from_str "1RB0RG_1LB1LC_0LD0RA_1LE---_1LF0RF_1RC0LC_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_0RD0LA_1RE---_1RF0LF_1LC0RC_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6648_02 : ~halts (TM_from_str "1RB0RG_1LB1LC_0LD0RA_1RE0LE_0RF1LC_1LC1RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6648_03 : ~halts (TM_from_str "1RB0RG_1LB1LC_0RD1LF_1LF1RE_1RC0LC_0LE0RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1111 d1a=11 *)
Lemma sbc7_6648_04 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LA1LD_0LE0LC_0RF---_1RA1RF_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1RA1RD_0RE0RC_0LF---_1LA1LF_1RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_6648_05 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LD0LD_1LE0RE_0RF0LC_---1LG_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1RD0RD_1RE0LE_0LF0RC_---1RG_1LA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_6648_06 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LD0LD_1LE0RE_1RF0LC_---0RG_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1RD0RD_1RE0LE_1LF0RC_---0LG_1LA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_6648_07 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LD0LD_1LE0RE_1RF0LC_---1LG_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1RD0RD_1RE0LE_1LF0RC_---1RG_1LA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6648_08 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LD0RD_1RE0LF_1RA1RD_1LD1LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0111 d1a=0111 *)
Lemma sbc7_6648_09 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LD0RG_0LE0LD_1RF0LC_0RA---_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1RD0LG_0RE0RD_1LF0RC_0LA---_1LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;1] [0;1;0;1] [0;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0111 d1a=0111 *)
Lemma sbc7_6648_10 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LD0RG_0LE0LD_1RF0LC_0RA---_1RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1RD0LG_0RE0RD_1LF0RC_0LA---_1LF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;1] [0;1;0;1] [0;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_6648_11 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LD1LF_0LE0LD_1RF0LC_0RA---_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1RD1RF_0RE0RD_1LF0RC_0LA---_0LD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_6648_12 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LD1LF_0LE0LD_1RF0LC_0RA---_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1RD1RF_0RE0RD_1LF0RC_0LA---_1LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_6648_13 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LD1LF_0LE0LD_1RF0LC_0RA---_1RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1RD1RF_0RE0RD_1LF0RC_0LA---_1LF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6648_14 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LD1LF_0LE0RB_1RF0LC_0RA---_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_1RD1RF_0RE0LB_1LF0RC_0LA---_0LD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.
