(* SBC7_11742.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11742) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11742_00 : ~halts (TM_from_str "1RB1RE_1LC0RE_0LE0LD_1LA---_1RF0LG_0RB0RF_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_11742_01 : ~halts (TM_from_str "1RB1RE_1LC0RE_0LE1RD_0RF1LB_1RD0LB_1RG0RF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11742_02 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RA0LD_1LA---_0LC1LF_0LB0LG_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_0LA0RD_1RA---_0RC1RF_0RB0RG_0RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11742_03 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RA0LD_1LA---_0LC1LF_0LG0LE_0RG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_0LA0RD_1RA---_0RC1RF_0RG0RE_0LG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11742_04 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RA0LD_1LA---_0LC1LF_1RE0LG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_0LA0RD_1RA---_0RC1RF_1LE0RG_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11742_05 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RA0LD_1LA---_0LC1LF_1RE0LG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_0LA0RD_1RA---_0RC1RF_1LE0RG_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11742_06 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RA0LD_1LA---_1RB1LF_0LB0LG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_0LA0RD_1RA---_1LB1RF_0RB0RG_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11742_07 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RA0LD_1LA---_1RB1LF_0LB0LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_0LA0RD_1RA---_1LB1RF_0RB0RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_11742_08 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RC1LD_1LA1RG_1RB1LF_0LD0LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_0LC1RD_1RA1LG_1LB1RF_0RD0RB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11742_09 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RE0LD_1LA---_1RB1LF_0LB0LG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_0LE0RD_1RA---_1LB1RF_0RB0RG_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11742_10 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RE0LD_1LA---_1RB1LF_0LB0LG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_0LE0RD_1RA---_1LB1RF_0RB0RG_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11742_11 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RE0LD_1LA---_1RB1LF_0LB0LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_0LE0RD_1RA---_1LB1RF_0RB0RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11742_12 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RE0LD_1LA---_1RB1LF_0LG0LG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_0LE0RD_1RA---_1LB1RF_0RG0RG_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11742_13 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RF0LD_1RA1LG_0RF---_1LC1RD_0LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11742_14 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RF0LD_1RA1LG_0RF---_1LE1RD_0LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
