(* SBC7_1224.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1224) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1224_00 : ~halts (TM_from_str "1RB0LB_0LC1RD_1RG0RD_0LE0LA_1LF1LG_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LD_1LG0LD_0RE0RA_1RF1RG_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1224_01 : ~halts (TM_from_str "1RB0LB_0LC1RE_0LD1LC_1RA0LB_1RF0RG_0RD---_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1224_02 : ~halts (TM_from_str "1RB0LB_0LC1RE_0RE1LD_1LB0RB_0LF0LA_1RG1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_0LE1RD_1RB0LB_0RF0RA_1LG1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1224_03 : ~halts (TM_from_str "1RB0LB_0LC1RE_1LA0RD_0RB0RF_1LC---_1RG0LB_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1224_04 : ~halts (TM_from_str "1RB0LB_0LC1RE_1LA0RD_0RB0RF_1LC---_1RG0LB_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0000 d1=0100 d1a=1 *)
Lemma sbc7_1224_05 : ~halts (TM_from_str "1RB0LB_0LC1RE_1LD1LB_1RC0LA_0RF0RE_1RD1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;0;0] [0;1;0;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_1224_06 : ~halts (TM_from_str "1RB0LB_0LC1RE_1LD1RC_---0LE_0RF1LF_0LG0RA_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1224_07 : ~halts (TM_from_str "1RB0LB_0LC1RE_1LF1LD_0RE---_0RA1LF_1LG0RB_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_1RF1RD_0LE---_0LA1RF_1RG0LB_1RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1224_08 : ~halts (TM_from_str "1RB0LB_0LC1RE_1RE0LD_1LA---_0LE0RF_1RG1LE_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_1LE0RD_1RA---_0RE0LF_1LG1RE_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1224_09 : ~halts (TM_from_str "1RB0LB_0LC1RE_1RE0LD_1LA---_1LB0LF_1LC0RG_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_1LE0RD_1RA---_1RB0RF_1RC0LG_1LF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1224_10 : ~halts (TM_from_str "1RB0LB_0LC1RE_1RE1LD_0LE0RF_0RF1LG_1LB0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_1LE1RD_0RE0LF_0LF1RG_1RB0LB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1224_11 : ~halts (TM_from_str "1RB0LB_0LC1RE_1RE1LD_0LE1LE_0RF1RG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_1LE1RD_0RE1RE_0LF1LG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1224_12 : ~halts (TM_from_str "1RB0LB_0LC1RF_0RE1LD_1LB0RE_1LF0RB_1RG0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LF_0LE1RD_1RB0LE_1RF0LB_1LG0RA_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1224_13 : ~halts (TM_from_str "1RB0LB_0LC1RF_0RE1LD_1LB0RE_1LF0RE_1RG0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LF_0LE1RD_1RB0LE_1RF0LE_1LG0RA_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1224_14 : ~halts (TM_from_str "1RB0LB_0LC1RF_1LD0RB_1LE1LG_1LA1LB_0RA1LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LF_1RD0LB_1RE1RG_1RA1RB_0LA1RC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
